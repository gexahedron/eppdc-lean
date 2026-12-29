module

public import Eppdc.SubDefs

/-!
# The checker: computational part

Everything in this file is evaluated by the kernel.  The data are natural numbers and lists of
natural numbers, all recursions are structural, and the arithmetic uses the functions on `Nat`
that the kernel evaluates directly.

**Encodings.**
* Vertices are `0, …, n - 1` in the natural order.
* A graph is a bit mask `c`: the edge `uv` with `u < v` is the bit `v (v - 1) / 2 + u`
  (`edgeIdx`).
* The start `v⁻` has the number `2 v` and `v⁺` the number `2 v + 1`; the *port* of the start
  number `i` is `8 i`.
* A matching of the ports is a number `A` whose byte at the bit position `p` is the partner of the
  port `p` (`get A p`).
* A system is a number `W` in base `8`: the words of the starts `0⁻, 0⁺, 1⁻, …` one after another,
  the lowest digit first, the vertex `v` as the digit `v + 1`, and the digit `7` after every word
  (`words`).
* A certificate is a list of pairs `(A, W)`: a system together with its terminal matching.
-/

@[expose] public section

namespace Eppdc.Compute

/-- The bit `i` of `m`. -/
def bit (m i : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m i) 1) 1

/-- The number of the edge `uv` in the bit mask of a graph. -/
def edgeIdx (u v : ℕ) : ℕ :=
  cond (Nat.blt u v) (Nat.add (Nat.div (Nat.mul v (Nat.sub v 1)) 2) u)
    (Nat.add (Nat.div (Nat.mul u (Nat.sub u 1)) 2) v)

/-! ### Matchings of ports -/

/-- The partner of the port `p` in the matching `A`. -/
def get (A p : ℕ) : ℕ := Nat.land (Nat.shiftRight A p) 255

/-- The matching induced by `A` after the contraction of the pair `{u, v}`, where `a` is the
partner of `u` and `b` the partner of `v`. -/
def contractAux (A u v a b : ℕ) : ℕ :=
  Nat.xor (Nat.xor A (Nat.shiftLeft (Nat.xor u b) a)) (Nat.shiftLeft (Nat.xor v a) b)

/-- The contraction of the pair `{u, v}` in all matchings of a list that do not contain it.
(The functions of this section use the recursors directly, which is faster in the kernel than
the compiled structural recursion.) -/
def contractAll (u v : ℕ) (L : List ℕ) : List ℕ :=
  List.rec [] (fun A _ ih => Bool.rec (contractAux A u v (get A u) (get A v) :: ih) ih
    (Nat.beq (get A u) v)) L

/-- Some matching of the list contains none of the pairs `{u, v}`, `{a, b}`, `{c, d}`. -/
def hasDisjoint (u v a b c d : ℕ) (L : List ℕ) : Bool :=
  List.rec false (fun A _ ih => Bool.rec (Bool.rec (Bool.rec true ih
    (Nat.beq (Nat.land (Nat.shiftRight A u) 255) v))
    ih (Nat.beq (Nat.land (Nat.shiftRight A c) 255) d)) ih
    (Nat.beq (Nat.land (Nat.shiftRight A a) 255) b)) L

/-- `f v l` for every way of writing `pre ++ post` as `v` and the list `l` of the others, with
`v` in `post`. -/
def allSplits (f : ℕ → List ℕ → Bool) (pre post : List ℕ) : Bool :=
  List.rec (motive := fun _ => List ℕ → Bool) (fun _ => true)
    (fun v post ih pre => cond (f v (List.append pre post)) (ih (v :: pre)) false) post pre

/-- The three perfect matchings of the four ports `S'` together with `{u, v}`. -/
def leafB (u : ℕ) (L : List ℕ) (v : ℕ) (S' : List ℕ) : Bool :=
  match S' with
  | [a, b, c, d] => cond (hasDisjoint u v a b c d L) (cond (hasDisjoint u v a c b d L)
      (hasDisjoint u v a d b c L) false) false
  | _ => false

/-- The step of `flexB`. -/
def flexStep (F : ℕ → List ℕ → List ℕ → Bool) (u : ℕ) (L : List ℕ) (v : ℕ) (S' : List ℕ) : Bool :=
  List.rec false (fun u' S'' _ => F u' S'' (contractAll u v L)) S'

/-- The test for flexibility by successive contraction.  `flexB k u S L` is `true` if every
perfect matching of the `2 k + 6` ports `u :: S` is closed by a member of `L`. -/
def flexB (k : ℕ) : ℕ → List ℕ → List ℕ → Bool :=
  Nat.rec (fun u S L => allSplits (leafB u L) [] S)
    (fun _ F u S L => allSplits (flexStep F u L) [] S) k

/-- The test for all perfect matchings that do not contain the pair `{u, q}`. -/
def flexUpB (k u q : ℕ) (S L : List ℕ) : Bool :=
  allSplits (fun v S' => cond (Nat.beq v q) true (flexStep (flexB k) u L v S')) [] S

/-- The ports `8 i, 8 (i + 1), …`, `k` in number. -/
def portsFrom : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, i => Nat.mul 8 i :: portsFrom k (Nat.add i 1)

/-! ### Systems -/

/-- Add a letter to the first word of a list of words. -/
def consHead (d : ℕ) : List (List ℕ) → List (List ℕ)
  | [] => [[d]]
  | w :: ws => (d :: w) :: ws

/-- The words of a system; the first argument bounds the number of digits. -/
def words : ℕ → ℕ → List (List ℕ)
  | 0, _ => []
  | k + 1, W => cond (Nat.beq W 0) [] (cond (Nat.beq (Nat.land W 7) 7)
      ([] :: words k (Nat.shiftRight W 3))
      (consHead (Nat.sub (Nat.land W 7) 1) (words k (Nat.shiftRight W 3))))

/-- The bit mask of the edges of a word. -/
def edgeMask : List ℕ → ℕ
  | [] => 0
  | a :: w => match w with
    | [] => 0
    | b :: _ => Nat.lor (Nat.shiftLeft 1 (edgeIdx a b)) (edgeMask w)

/-- The bit mask of the last letter of a word. -/
def lastMask : List ℕ → ℕ
  | [] => 0
  | a :: w => match w with
    | [] => Nat.shiftLeft 1 a
    | _ :: _ => lastMask w

/-- All letters are less than `n`, and none of them is in the set `vis` or occurs twice. -/
def pathB (n : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | vis, a :: w => cond (bit vis a) false
      (cond (Nat.blt a n) (pathB n (Nat.lor vis (Nat.shiftLeft 1 a)) w) false)

/-- The start number `i` allows the later letter `u`. -/
def signB (i v u : ℕ) : Bool :=
  cond (Nat.beq (Nat.land i 1) 1) (Nat.blt v u) (Nat.blt u v)

/-- The word `w` begins at the vertex of the start number `i`, is a path of the complete graph on
`0, …, n - 1`, and satisfies the sign condition unless `i` is in the list `free`. -/
def armB (n : ℕ) (free : List ℕ) (i : ℕ) : List ℕ → Bool
  | [] => false
  | a :: w => cond (Nat.beq a (Nat.shiftRight i 1))
      (cond (pathB n 0 (a :: w)) (cond (w.all (signB i a)) true (free.any (Nat.beq i))) false) false

/-- `armB` for the starts with the numbers `i, i + 1, …`. -/
def armsB (n : ℕ) (free : List ℕ) : ℕ → List (List ℕ) → Bool
  | _, [] => true
  | i, w :: ws => cond (armB n free i w) (armsB n free (Nat.add i 1) ws) false

/-- `o`, `t`, `m` are the sets of the elements that occur at least once, twice, three times in the
sets considered so far; after the sets of the list, the elements that occur at all are those of
`c`, and they occur exactly twice. -/
def twiceB (c : ℕ) : ℕ → ℕ → ℕ → List ℕ → Bool
  | o, t, m, [] => cond (Nat.beq o c) (cond (Nat.beq t c) (Nat.beq m 0) false) false
  | o, t, m, e :: l =>
      twiceB c (Nat.lor o e) (Nat.lor t (Nat.land o e)) (Nat.lor m (Nat.land t e)) l

/-- The number `A` is a matching of the ports `S` that pairs ports with the same last letter. -/
def mateB (S : List ℕ) (A : ℕ) (lasts : List ℕ) : Bool :=
  S.all fun p => cond (S.any (Nat.beq (get A p)))
    (cond (Nat.beq (get A (get A p)) p) (cond (Nat.beq (get A p) p) false
      (Nat.beq (lasts.getD (Nat.shiftRight (get A p) 3) 0) (lasts.getD (Nat.shiftRight p 3) 0)))
      false) false

/-- The test for a (relaxed) system on the graph `c` with the vertices `0, …, n - 1`. -/
def wordsB (n c : ℕ) (free : List ℕ) (ws : List (List ℕ)) : Bool :=
  cond (Nat.beq ws.length (Nat.mul 2 n)) (cond (armsB n free 0 ws)
    (cond (twiceB c 0 0 0 (ws.map edgeMask))
      (twiceB (Nat.sub (Nat.shiftLeft 1 n) 1) 0 0 0 (ws.map lastMask)) false) false) false

/-- The test for a system together with its terminal matching. -/
def sysB (n c : ℕ) (free : List ℕ) (x : ℕ × ℕ) : Bool :=
  cond (wordsB n c free (words (Nat.mul 32 n) x.2))
    (mateB (portsFrom (Nat.mul 2 n) 0) x.1 ((words (Nat.mul 32 n) x.2).map lastMask)) false

/-- The test for all perfect matchings of the starts, for `n = k + 3` vertices. -/
def flexAllB (k : ℕ) (L : List ℕ) : Bool :=
  flexB k 0 (portsFrom (Nat.add (Nat.mul 2 k) 5) 1) L

end Eppdc.Compute
