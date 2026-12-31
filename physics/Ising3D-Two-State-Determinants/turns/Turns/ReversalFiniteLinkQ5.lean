import Turns.ReversalFiniteAlias
import Turns.ReversalFiniteQ5
import Turns.ReversalFiniteLinkQ2

/-! # Substituting the degree-six equation, q = 5 -/
noncomputable section
namespace Turns.Reversal.Conv.Q5
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 1000000

theorem link4 :
    Conv.compare (4 / Residue.rootExponent 4) (written 5 4 (archive 4)) f4 = true :=
  @compare_of_residue 5 2 4 f4 Q2.f4 (by decide) (by decide) rfl Q2.link4

theorem entry4 : e4.left = reducedArchive 5 4 :=
  checked_entry 5 4 f4 e4.b (by decide +kernel) link4

theorem link12 :
    Conv.compare (12 / Residue.rootExponent 12) (written 5 12 (archive 12)) f12 = true :=
  @compare_of_residue 5 2 12 f12 Q2.f12 (by decide) (by decide) rfl Q2.link12

theorem entry12 : e12.left = reducedArchive 5 12 :=
  checked_entry 5 12 f12 e12.b (by decide +kernel) link12

theorem link18 :
    Conv.compare (18 / Residue.rootExponent 18) (written 5 18 (archive 18)) f18 = true :=
  by decide +kernel

theorem entry18 : e18.left = reducedArchive 5 18 :=
  checked_entry 5 18 f18 e18.b (by decide +kernel) link18

theorem link8 :
    Conv.compare (8 / Residue.rootExponent 8) (written 5 8 (archive 8)) f8 = true :=
  @compare_of_residue 5 2 8 f8 Q2.f8 (by decide) (by decide) rfl Q2.link8

theorem entry8 : e8.left = reducedArchive 5 8 :=
  checked_entry 5 8 f8 e8.b (by decide +kernel) link8

theorem link24 :
    Conv.compare (24 / Residue.rootExponent 24) (written 5 24 (archive 24)) f24 = true :=
  @compare_of_residue 5 2 24 f24 Q2.f24 (by decide) (by decide) rfl Q2.link24

theorem entry24 : e24.left = reducedArchive 5 24 :=
  checked_entry 5 24 f24 e24.b (by decide +kernel) link24

theorem link10 :
    Conv.compare (10 / Residue.rootExponent 10) (written 5 10 (archive 10)) f10 = true :=
  @compare_of_residue 5 2 10 f10 Q2.f10 (by decide) (by decide) rfl Q2.link10

theorem entry10 : e10.left = reducedArchive 5 10 :=
  checked_entry 5 10 f10 e10.b (by decide +kernel) link10

theorem link30 :
    Conv.compare (30 / Residue.rootExponent 30) (written 5 30 (archive 30)) f30 = true :=
  @compare_of_residue 5 2 30 f30 Q2.f30 (by decide) (by decide) rfl Q2.link30

theorem entry30 : e30.left = reducedArchive 5 30 :=
  checked_entry 5 30 f30 e30.b (by decide +kernel) link30

theorem link14 :
    Conv.compare (14 / Residue.rootExponent 14) (written 5 14 (archive 14)) f14 = true :=
  @compare_of_residue 5 2 14 f14 Q2.f14 (by decide) (by decide) rfl Q2.link14

theorem entry14 : e14.left = reducedArchive 5 14 :=
  checked_entry 5 14 f14 e14.b (by decide +kernel) link14

theorem link16 :
    Conv.compare (16 / Residue.rootExponent 16) (written 5 16 (archive 16)) f16 = true :=
  @compare_of_residue 5 2 16 f16 Q2.f16 (by decide) (by decide) rfl Q2.link16

theorem entry16 : e16.left = reducedArchive 5 16 :=
  checked_entry 5 16 f16 e16.b (by decide +kernel) link16

theorem link20 :
    Conv.compare (20 / Residue.rootExponent 20) (written 5 20 (archive 20)) f20 = true :=
  @compare_of_residue 5 2 20 f20 Q2.f20 (by decide) (by decide) rfl Q2.link20

theorem entry20 : e20.left = reducedArchive 5 20 :=
  checked_entry 5 20 f20 e20.b (by decide +kernel) link20

theorem link22 :
    Conv.compare (22 / Residue.rootExponent 22) (written 5 22 (archive 22)) f22 = true :=
  @compare_of_residue 5 2 22 f22 Q2.f22 (by decide) (by decide) rfl Q2.link22

theorem entry22 : e22.left = reducedArchive 5 22 :=
  checked_entry 5 22 f22 e22.b (by decide +kernel) link22

theorem link : rows.map Pieces.left = [4,12,18,8,24,10,30,14,16,20,22].map (reducedArchive 5) := by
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

end Turns.Reversal.Conv.Q5
