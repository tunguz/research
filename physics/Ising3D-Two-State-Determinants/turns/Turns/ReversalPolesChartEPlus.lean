import Turns.ReversalPolesChartData

/-! The EPlus chart identity on the ordinary reversal locus. -/
namespace Turns.Reversal.Poles.Finite.EPlus
set_option maxRecDepth 1000000
set_option maxHeartbeats 0

def t : Chart := .e true

def G12 : Chain := terms [
  33816576,17301504]

def W12 : Chain := terms [
  33554432,33816576,34078720,34603008,17301568,17563712,17825856,33816704,17301632,17563776,34603136,17039552,
  16777472,17039616,16777218,33554498,17039426,17301570,17563714,34603074,34078850,33554626,34078914,16777474,
  17039364,17563652,34603012,17563716,17301636,33554628,16777222,33816582,17301510,33816646,17301574,16777224,
  17039368,34078728]

private theorem step12 {R : ℕ → Poly} (h : ArchiveRows R) :
    ev G12 ∈ subIdeal R t.assign :=
  row_mem t F12 G12 ⟨by decide, by decide, by decide⟩ (by decide : 12 ≠ 18)
    h.row12 (by decide +kernel)

def G8 : Chain := terms [
  34603008,33554496,33816640,17301568,16777344,16777218,33554436]

def W8 : Chain := terms [
  33554496,17039424,33554560,33816704,16777218,33816578,33554498,17039490,33554626,33554436,17039364,16777284,
  33816644,16777348,33554438,16777286]

private theorem step8 {R : ℕ → Poly} (h : ArchiveRows R) :
    ev G8 ∈ subIdeal R t.assign :=
  row_mem t F8 G8 ⟨by decide, by decide, by decide⟩ (by decide : 8 ≠ 18)
    h.row8 (by decide +kernel)

def G10 : Chain := terms [
  16777216,17301504,34603008,33816640,17563712,16777344,33816578,17563650,34603010,16777282,17039426,34078786,
  16777346,16777220,16777284,16777222]

def W10 : Chain := terms [
  33816576,33554496,17039424,33816704,33554624,33554434,33816578,16777282,33816642,33554562]

private theorem step10 {R : ℕ → Poly} (h : ArchiveRows R) :
    ev G10 ∈ subIdeal R t.assign :=
  row_mem t F10 G10 ⟨by decide, by decide, by decide⟩ (by decide : 10 ≠ 18)
    h.row10 (by decide +kernel)

def G24 : Chain := terms [
  16777216,17039360,17301504,34603008,33554496,33816640,17301568,33816704,34078848,16777218,33554498,33816642,
  34078786,16777220,33816580,34078724]

def W24 : Chain := terms [
  16777216,16777280]

private theorem step24 {R : ℕ → Poly} (h : ArchiveRows R) :
    ev G24 ∈ subIdeal R t.assign :=
  row_mem t F24 G24 ⟨by decide, by decide, by decide⟩ (by decide : 24 ≠ 18)
    h.row24 (by decide +kernel)

def G30 : Chain := terms [
  33554432,17039360,34078720,34603008,16777280,17301568,17563712,33816704,34078848,33554624,17039552,16777218,
  17301506,17563650,34603010,17301570,33554562,17039490,17301634,33554436,17039364,17301508,33816644,34078788,
  33554438,17039366,17301510]

def W30 : Chain := terms [
  33554432]

private theorem step30 {R : ℕ → Poly} (h : ArchiveRows R) :
    ev G30 ∈ subIdeal R t.assign :=
  row_mem t F30 G30 ⟨by decide, by decide, by decide⟩ (by decide : 30 ≠ 18)
    h.row30 (by decide +kernel)

def G14 : Chain := terms [
  16777216,17039360,17301504,17825792,18087936,33554496,33816640,17301568,17563712,18088000,16777344,33816704,
  16777408,33554688,16777218,33816578,34078722,34603010,18087938,35127298,17039426,34078786,34340930,33554562,
  17039490,34340994,34603138,17039554,34078914,33554690,33554436,17563652,34603012,17039428,17563716,33554564,
  17039492,34078852,16777412,16777222,17039366,34603014,16777286,33816646,17301574,16777350,16777224,33554442]

def W14 : Chain := terms [
  16777218]

private theorem step14 {R : ℕ → Poly} (h : ArchiveRows R) :
    ev G14 ∈ subIdeal R t.assign :=
  row_mem t F14 G14 ⟨by decide, by decide, by decide⟩ (by decide : 14 ≠ 18)
    h.row14 (by decide +kernel)

def G16 : Chain := terms [
  33554432,17301504,17563648,17825792,18087936,18350080,33554496,33816640,34078784,17563712,34865216,35127360,
  33816704,17301632,17825920,34865280,18350208,16777408,17039552,34078912,16777472,33816832,16777536,17039362,
  34078722,34340866,34603010,34865154,33554498,17301570,34340930,34603074,18350146,16777346,17039490,34340994,
  34603138,33816770,34341058,34603202,33554690,17039618,34078978,33554754,33554436,17039364,17825796,35127300,
  34078788,17563716,17825860,33816708,33554628,33554692,33816582,34078726,17563654,34603014,16777286,17563718,
  33554566,33554630,33816584,17563656,34603016,16777288,17039432,34078792,16777352,16777226,16777290,16777228]

def W16 : Chain := terms [
  16777216]

private theorem step16 {R : ℕ → Poly} (h : ArchiveRows R) :
    ev G16 ∈ subIdeal R t.assign :=
  row_mem t F16 G16 ⟨by decide, by decide, by decide⟩ (by decide : 16 ≠ 18)
    h.row16 (by decide +kernel)

def rows : List (Chain × Chain) := [
  (G12,W12),
  (G8,W8),
  (G10,W10),
  (G24,W24),
  (G30,W30),
  (G14,W14),
  (G16,W16)]

private theorem checked : zero (witness rows) = true := by
  decide +kernel

theorem unit {R : ℕ → Poly} (h : ArchiveRows R) : 1 ∈ subIdeal R t.assign := by
  refine unit_mem _ rows ?_ checked
  intro z hz
  simp only [rows,List.mem_cons,List.not_mem_nil,or_false] at hz
  rcases hz with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact step12 h
  · exact step8 h
  · exact step10 h
  · exact step24 h
  · exact step30 h
  · exact step14 h
  · exact step16 h

end Turns.Reversal.Poles.Finite.EPlus
