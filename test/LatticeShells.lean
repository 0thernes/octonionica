module
-- SPDX-License-Identifier: Apache-2.0
import all OctonionicaProofs.Spec

open Octonionica.Spec

-- Export the actual Pillar IV definitions for the independent integer count.
public def main : IO Unit := do
  IO.println golayRows
  IO.println (twoE8MinimalShell.map fun x => [x.e0, x.e1, x.e2, x.e3, x.e4, x.e5, x.e6, x.e7])
  IO.println (e4Series 61)
  IO.println (ramanujanTauSeries 61)
