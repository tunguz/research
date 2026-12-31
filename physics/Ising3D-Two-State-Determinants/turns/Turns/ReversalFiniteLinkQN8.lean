import Turns.ReversalFiniteAlias
import Turns.ReversalFiniteQN8
import Turns.ReversalFiniteLinkQ4

/-! # Substituting the degree-six equation, q = -8 -/
noncomputable section
namespace Turns.Reversal.Conv.QN8
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem link4 :
    Conv.compare (4 / Residue.rootExponent 4) (written (-8) 4 (archive 4)) f4 = true :=
  @compare_of_residue (-8) 4 4 f4 Q4.f4 (by decide) (by decide) rfl Q4.link4

theorem entry4 : e4.left = reducedArchive (-8) 4 :=
  checked_entry (-8) 4 f4 e4.b (by decide +kernel) link4

theorem link12 :
    Conv.compare (12 / Residue.rootExponent 12) (written (-8) 12 (archive 12)) f12 = true :=
  @compare_of_residue (-8) 4 12 f12 Q4.f12 (by decide) (by decide) rfl Q4.link12

theorem entry12 : e12.left = reducedArchive (-8) 12 :=
  checked_entry (-8) 12 f12 e12.b (by decide +kernel) link12

theorem link18 :
    Conv.compare (18 / Residue.rootExponent 18) (written (-8) 18 (archive 18)) f18 = true :=
  by decide +kernel

theorem entry18 : e18.left = reducedArchive (-8) 18 :=
  checked_entry (-8) 18 f18 e18.b (by decide +kernel) link18

theorem link8 :
    Conv.compare (8 / Residue.rootExponent 8) (written (-8) 8 (archive 8)) f8 = true :=
  @compare_of_residue (-8) 4 8 f8 Q4.f8 (by decide) (by decide) rfl Q4.link8

theorem entry8 : e8.left = reducedArchive (-8) 8 :=
  checked_entry (-8) 8 f8 e8.b (by decide +kernel) link8

theorem link24 :
    Conv.compare (24 / Residue.rootExponent 24) (written (-8) 24 (archive 24)) f24 = true :=
  @compare_of_residue (-8) 4 24 f24 Q4.f24 (by decide) (by decide) rfl Q4.link24

theorem entry24 : e24.left = reducedArchive (-8) 24 :=
  checked_entry (-8) 24 f24 e24.b (by decide +kernel) link24

theorem link10 :
    Conv.compare (10 / Residue.rootExponent 10) (written (-8) 10 (archive 10)) f10 = true :=
  @compare_of_residue (-8) 4 10 f10 Q4.f10 (by decide) (by decide) rfl Q4.link10

theorem entry10 : e10.left = reducedArchive (-8) 10 :=
  checked_entry (-8) 10 f10 e10.b (by decide +kernel) link10

theorem link30 :
    Conv.compare (30 / Residue.rootExponent 30) (written (-8) 30 (archive 30)) f30 = true :=
  @compare_of_residue (-8) 4 30 f30 Q4.f30 (by decide) (by decide) rfl Q4.link30

theorem entry30 : e30.left = reducedArchive (-8) 30 :=
  checked_entry (-8) 30 f30 e30.b (by decide +kernel) link30

theorem link14 :
    Conv.compare (14 / Residue.rootExponent 14) (written (-8) 14 (archive 14)) f14 = true :=
  @compare_of_residue (-8) 4 14 f14 Q4.f14 (by decide) (by decide) rfl Q4.link14

theorem entry14 : e14.left = reducedArchive (-8) 14 :=
  checked_entry (-8) 14 f14 e14.b (by decide +kernel) link14

theorem link16 :
    Conv.compare (16 / Residue.rootExponent 16) (written (-8) 16 (archive 16)) f16 = true :=
  @compare_of_residue (-8) 4 16 f16 Q4.f16 (by decide) (by decide) rfl Q4.link16

theorem entry16 : e16.left = reducedArchive (-8) 16 :=
  checked_entry (-8) 16 f16 e16.b (by decide +kernel) link16

theorem link20 :
    Conv.compare (20 / Residue.rootExponent 20) (written (-8) 20 (archive 20)) f20 = true :=
  @compare_of_residue (-8) 4 20 f20 Q4.f20 (by decide) (by decide) rfl Q4.link20

theorem entry20 : e20.left = reducedArchive (-8) 20 :=
  checked_entry (-8) 20 f20 e20.b (by decide +kernel) link20

theorem link22 :
    Conv.compare (22 / Residue.rootExponent 22) (written (-8) 22 (archive 22)) f22 = true :=
  @compare_of_residue (-8) 4 22 f22 Q4.f22 (by decide) (by decide) rfl Q4.link22

theorem entry22 : e22.left = reducedArchive (-8) 22 :=
  checked_entry (-8) 22 f22 e22.b (by decide +kernel) link22

theorem link : rows.map Pieces.left = [4,12,18,8,24,10,30,14,16,20,22].map (reducedArchive (-8)) := by
  simp only [rows, List.map_cons, List.map_nil, entry4,
    entry12,
    entry18,
    entry8,
    entry24,
    entry10,
    entry30,
    entry14,
    entry16,
    entry20,
    entry22]

end Turns.Reversal.Conv.QN8
