module

public import Eppdc.Branch.Links
public import Eppdc.Branch.Assemble
public import Eppdc.Branch.Units
public import Eppdc.Branch.FlexibleUnit
public import Eppdc.Branch.Constructions
public import Eppdc.Branch.Host
public import Eppdc.Branch.Single
public import Eppdc.Branch.Bridge
public import Eppdc.Branch.Double
public import Eppdc.Branch.Glue

/-!
# Bridges and cut vertices

* `Links`: `branch:suppress`, `lem:split`, `branch:upto`, `lem:conditional`.
* `Assemble`: assembling a system from continued arms.
* `Units`: `branch:unit-system`, `branch:unit`.
* `FlexibleUnit`, `Constructions`: `branch:flexible-unit`, `branch:bare`, `branch:single`,
  `lem:expose`.
* `Host`: `branch:leaf` and the systems on a union with a common vertex.
* `Single`, `Bridge`: `lem:bridge`.
* `Double`, `Glue`: `lem:glue`.
-/
