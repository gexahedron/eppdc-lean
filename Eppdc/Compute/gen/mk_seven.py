import subprocess,sys
S=sys.argv[1]
G={"231":["01","12","13","23","24","34"],"321":["01","02","12","13","23","34"],"222":["01","12","23","24","34"]}
idx=lambda u,v:v*(v-1)//2+u
o='''module

public import Eppdc.Compute.Classify

/-!
# Three flexible orders of five vertices

The graphs `G₅` in the proof of `ind:Htwo` for `n = 7`, in the order `0, 1, 2, 3, 4`, with systems
found by `gen/certs.cpp` and checked by the kernel.
-/

@[expose] public section

namespace Eppdc.Compute

open Eppdc SimpleGraph
'''
for k,E in G.items():
    c=sum(1<<idx(int(e[0]),int(e[1])) for e in E)
    r=subprocess.run(["taskpolicy","-b","nice","-n","19",S+"/certs","5","400","1","%x"%c],capture_output=True,text=True,check=True).stdout.split()
    assert int(r[0],16)==c; m=int(r[1]); print(k,hex(c),m,file=sys.stderr)
    edges=", ".join(f"s({e[0]}, {e[1]})" for e in E)
    o+=f'''
/-- The graph on `Fin 5` with the edges {", ".join("`"+e+"`" for e in E)}. -/
def seven{k} : SimpleGraph (Fin 5) := .fromEdgeSet {{{edges}}}

theorem isMask_seven{k} : IsMask seven{k} 0x{c:x} := by
  unfold IsMask seven{k}
  simp only [fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff]
  decide

/-- Systems on `seven{k}`. -/
def certSeven{k} : List (ℕ × ℕ) := [
'''+",\n".join(f"  (0x{r[2+2*j]}, 0x{r[3+2*j]})" for j in range(m))+f''']

/-- The natural order of `seven{k}` is flexible. -/
theorem isFlexible_seven{k} : IsFlexible (finOGraph seven{k}) :=
  (checkFlexible_fin (k := 2) (by norm_num) isMask_seven{k} (L := certSeven{k})
    (by decide +kernel)).isFlexible
'''
o+="\nend Eppdc.Compute\n"
open(S+"/Seven.lean","w").write(o)
