import Nodes
import Lean

/-! Synchronize the JSON witness with the rational table.
The elaborator reads the decimal strings as an integer mantissa and
a base-ten scale. The equality after division is checked by the kernel.
The mathematical certificate uses the rational table directly. -/
namespace Aloha.Witness
open Lean Numeric

def columns (r : Node) : List Rat :=
  [r.a,r.ell0,r.ell1,r.g0,r.g1,r.G0,r.G1,r.d0,r.d1,r.C0,r.C1,r.ds,
   r.sigma,r.ad,r.aG,r.ac,r.c,r.ads,r.bonus,r.mix,r.Gs,r.gs]

def decimal (s : String) : Except String (Int × Nat) := do
  let negative := s.startsWith "-"
  let digits := if negative then (s.drop 1).toString else s
  let (whole,frac) ← match digits.splitOn "." with
    | [a] => pure (a,"")
    | [a,b] => do
      if b.isEmpty then throw s!"missing fractional digits in {s}"
      pure (a,b)
    | _ => throw s!"bad decimal {s}"
  if whole.isEmpty then throw s!"missing integer part in {s}"
  let some n := (whole ++ frac).toNat? | throw s!"bad digits in {s}"
  return (if negative then -(n:Int) else (n:Int),frac.length)

def read (s : String) : Except String (List (List (Int × Nat))) := do
  let j ← Json.parse s
  unless (← (← j.getObjVal? "bound").getStr?) = "21/40" do throw "unexpected bound"
  let rs ← (← j.getObjVal? "nodes").getArr?
  unless rs.size = 110 do throw s!"expected 110 rows, got {rs.size}"
  rs.toList.mapM fun row => do
    let entries ← row.getArr?
    unless entries.size = 22 do throw s!"expected 22 columns, got {entries.size}"
    entries.toList.mapM fun v => do decimal (← v.getStr?)

def value (p : Int × Nat) : Rat := (p.1 : Rat) / ((10 : Rat) ^ p.2)

private def source := include_str "../data/witness.json"

elab "witness_data%" : term => do
  match read source with
  | .error msg => throwError "Invalid witness JSON: {msg}"
  | .ok rows =>
    for row in rows, r in nodes, i in [0:rows.length] do
      for entry in row, q in columns r, col in [1:23] do
        if value entry != q then
          throwError "Witness mismatch at node {i}, column {col}: JSON has {value entry}, Nodes.lean has {q}"
    return toExpr rows

set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

noncomputable def fileRows : List (List (Int × Nat)) := witness_data%

theorem exact_table : fileRows.map (List.map value) = nodes.map columns := by decide +kernel

#print axioms exact_table
end Aloha.Witness
