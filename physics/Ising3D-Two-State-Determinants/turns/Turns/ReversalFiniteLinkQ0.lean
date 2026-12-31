import Turns.ReversalFiniteIdentify
import Turns.ReversalFiniteQ0

/-! # Substituting the degree-six equation, q = 0 -/
noncomputable section
namespace Turns.Reversal.Conv.Q0
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem link12 :
    Conv.compare (12 / Residue.rootExponent 12) (written 0 12 (archive 12)) f12 = true :=
  by decide +kernel

theorem entry12 : e12.left = reducedArchive 0 12 :=
  checked_entry 0 12 f12 e12.b (by decide +kernel) link12

theorem link18 :
    Conv.compare (18 / Residue.rootExponent 18) (written 0 18 (archive 18)) f18 = true :=
  by decide +kernel

theorem entry18 : e18.left = reducedArchive 0 18 :=
  checked_entry 0 18 f18 e18.b (by decide +kernel) link18

theorem link8 :
    Conv.compare (8 / Residue.rootExponent 8) (written 0 8 (archive 8)) f8 = true :=
  by decide +kernel

theorem entry8 : e8.left = reducedArchive 0 8 :=
  checked_entry 0 8 f8 e8.b (by decide +kernel) link8

theorem link24 :
    Conv.compare (24 / Residue.rootExponent 24) (written 0 24 (archive 24)) f24 = true :=
  by decide +kernel

theorem entry24 : e24.left = reducedArchive 0 24 :=
  checked_entry 0 24 f24 e24.b (by decide +kernel) link24

theorem link10 :
    Conv.compare (10 / Residue.rootExponent 10) (written 0 10 (archive 10)) f10 = true :=
  by decide +kernel

theorem entry10 : e10.left = reducedArchive 0 10 :=
  checked_entry 0 10 f10 e10.b (by decide +kernel) link10

theorem link30 :
    Conv.compare (30 / Residue.rootExponent 30) (written 0 30 (archive 30)) f30 = true :=
  by decide +kernel

theorem entry30 : e30.left = reducedArchive 0 30 :=
  checked_entry 0 30 f30 e30.b (by decide +kernel) link30

theorem link14 :
    Conv.compare (14 / Residue.rootExponent 14) (written 0 14 (archive 14)) f14 = true :=
  by decide +kernel

theorem entry14 : e14.left = reducedArchive 0 14 :=
  checked_entry 0 14 f14 e14.b (by decide +kernel) link14

theorem link16 :
    Conv.compare (16 / Residue.rootExponent 16) (written 0 16 (archive 16)) f16 = true :=
  by decide +kernel

theorem entry16 : e16.left = reducedArchive 0 16 :=
  checked_entry 0 16 f16 e16.b (by decide +kernel) link16

theorem link20 :
    Conv.compare (20 / Residue.rootExponent 20) (written 0 20 (archive 20)) f20 = true :=
  by decide +kernel

theorem entry20 : e20.left = reducedArchive 0 20 :=
  checked_entry 0 20 f20 e20.b (by decide +kernel) link20

theorem link22 :
    Conv.compare (22 / Residue.rootExponent 22) (written 0 22 (archive 22)) f22 = true :=
  by decide +kernel

theorem entry22 : e22.left = reducedArchive 0 22 :=
  checked_entry 0 22 f22 e22.b (by decide +kernel) link22

theorem link : rows.map Pieces.left = [12,18,8,24,10,30,14,16,20,22].map (reducedArchive 0) := by
  simp only [rows, List.map_cons, List.map_nil, entry12,
    entry18,
    entry8,
    entry24,
    entry10,
    entry30,
    entry14,
    entry16,
    entry20,
    entry22]

end Turns.Reversal.Conv.Q0
