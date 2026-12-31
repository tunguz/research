import Turns.ReversalFinitePower
import Turns.ReversalPolesChartWeight

/-! # Encoding the homogeneous substituted rows

The degree fixes the exponent of the reversal variable, which is left
out of the packing. The two integer indices use radices 17 and 33. -/
noncomputable section
namespace Turns.Reversal.Conv
open MvPolynomial

def cell (k i c : ℕ) : Blk := (k, (c % 3) <<< (32*i))

theorem cell_value (w k i c : ℕ) (hi : i < 18513) :
    ep w (cell k i c) = (c : Poly) * mono w k i := by
  have hm : (c : Poly) = ((c%3 : ℕ) : Poly) := by
    rw [← map_natCast (MvPolynomial.C : ZMod 3 →+* Poly) c,
      ← map_natCast (MvPolynomial.C : ZMod 3 →+* Poly) (c%3), ZMod.natCast_mod]
  rw [hm]
  rcases show c % 3 = 0 ∨ c % 3 = 1 ∨ c % 3 = 2 by omega with h | h | h
  · have he : Pack.unpack 0 = 0 := by
      ext j
      simp [Pack.unpack_coeff]
    rw [cell,h, Nat.zero_shiftLeft]
    simp only [ep, he, map_zero, Nat.cast_zero, zero_mul]
  · rw [cell,h, Nat.cast_one]
    exact atom_value w k i false false hi
  · have h₃ : (3 : Poly) = 0 := by simpa using CharP.cast_eq_zero Poly 3
    rw [cell,h, show ((2:ℕ) : Poly) = -1 by push_cast; linear_combination h₃]
    exact atom_value w k i false true hi

def putTerm (a b d e g h c : ℕ) (t : Shift) : Blk :=
  cell (h + 17*g + 289*(e + t.2.1) + 4913*t.2.2.1)
    (b + 2*t.1 + 33*a + 1089*d) (c*t.2.2.2)

def putMono (q : ℤ) (a b _r d e g h i c : ℕ) : Input :=
  (terms q i).map (putTerm a b d e g h c)

def putRow (q : ℤ) (xs : List ℕ) : List Input :=
  xs.map (Poles.Finite.decode (putMono q))

theorem putTerm_value {w a b r d e g h i c : ℕ} (hw : w ≤ 32)
    (hdeg : Poles.Finite.deg a b r d e g h i c = w) (t : Shift)
    (ht : t.1 + t.2.1 + t.2.2.1 = i) :
    ep w (putTerm a b d e g h c t) =
      ((c : Poly) * X 4^a * X 3^b * X 6^r * X 5^d * X 2^e * X 1^g * X 0^h) * denote t := by
  unfold Poles.Finite.deg at hdeg
  rcases t with ⟨x,y,z,m⟩
  dsimp only at ht
  let K := h + 17*g + 289*(e + y) + 4913*z
  let I := b + 2*x + 33*a + 1089*d
  change ep w (cell K I (c*m)) = _
  rw [cell_value _ _ _ _ (by unfold I; omega)]
  have h1 : K % 17 = h := by unfold K; omega
  have h2 : K / 17 % 17 = g := by unfold K; omega
  have h3 : K / 289 % 17 = e + y := by unfold K; omega
  have h4 : K / 4913 = z := by unfold K; omega
  have h5 : I % 33 = b + 2*x := by unfold I; omega
  have h6 : I / 33 % 33 = a := by unfold I; omega
  have h7 : I / 1089 = d := by unfold I; omega
  have h8 : w - deg K I = r := by
    rw [deg, outer, light, h1,h2,h3,h4,h5,h6,h7]
    omega
  rw [mono,h8,h1,h2,h3,h4,h5,h6,h7]
  simp only [denote,Nat.cast_mul,pow_add]
  ring

def written (q : ℤ) (n : ℕ) (xs : List ℕ) : List Input :=
  let w := n / Residue.rootExponent n
  [cell (4913*(w/2)) 0 (-Residue.target q n).val] :: putRow q xs

theorem putMono_value {w a b r d e g h i c : ℕ} (hw : w ≤ 32)
    (hdeg : Poles.Finite.deg a b r d e g h i c = w) (q : ℤ) :
    evaluate w (putMono q a b r d e g h i c) =
      eval₂Hom C (Poles.substitute q) (Poles.Finite.mono a b r d e g h i c) := by
  let p : Poly := (c : Poly) * X 4^a * X 3^b * X 6^r * X 5^d * X 2^e * X 1^g * X 0^h
  trans p * ((terms q i).map denote).sum
  · have dm (l : List Poly) : p * l.sum = (l.map (p * ·)).sum := by
      induction l with
      | nil => simp
      | cons x l ih => simp [mul_add, ih]
    rw [evaluate, putMono, List.map_map, dm, List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    exact putTerm_value hw hdeg t (terms_degree q ht)
  rw [terms_value]
  simp [Poles.Finite.mono,p,Poles.substitute]

theorem putRow_value {w : ℕ} (hw : w ≤ 32) (q : ℤ) (xs : List ℕ)
    (h : xs.all (fun x => Poles.Finite.decode Poles.Finite.deg x == w) = true) :
    evaluate w (putRow q xs).flatten =
      eval₂Hom C (Poles.substitute q) (Poles.Finite.polynomial xs) := by
  induction xs with
  | nil => simp [putRow, evaluate, Poles.Finite.polynomial]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    have he : evaluate w (Poles.Finite.decode (putMono q) x) =
        eval₂Hom C (Poles.substitute q) (Poles.Finite.decode Poles.Finite.mono x) := by
      unfold Poles.Finite.decode at *
      exact putMono_value hw h.1 q
    change evaluate w ((Poles.Finite.decode (putMono q) x :: putRow q xs).flatten) =
      eval₂Hom C (Poles.substitute q) (Poles.Finite.decode Poles.Finite.mono x + Poles.Finite.polynomial xs)
    rw [List.flatten_cons, map_add, ← he, ← ih h.2]
    simp only [evaluate, List.map_append, List.sum_append]

theorem target_value (w : ℕ) (hw : 2 ∣ w) (z : ZMod 3) :
    ep w (cell (4913*(w/2)) 0 (-z).val) = -C z * X 7 ^ (w/2) := by
  rw [cell_value _ _ _ _ (by decide)]
  have hk : mono w (4913*(w/2)) 0 = X 7 ^ (w/2) := by
    have he : deg (4913*(w/2)) 0 = w := by unfold deg outer light; omega
    rw [mono,he,Nat.sub_self,
      show 4913*(w/2)%17 = 0 by omega, show 4913*(w/2)/17%17 = 0 by omega,
      show 4913*(w/2)/289%17 = 0 by omega, show 4913*(w/2)/4913 = w/2 by omega]
    simp
  rw [hk, ← map_natCast (MvPolynomial.C : ZMod 3 →+* Poly), ZMod.natCast_zmod_val, map_neg]

end Turns.Reversal.Conv
