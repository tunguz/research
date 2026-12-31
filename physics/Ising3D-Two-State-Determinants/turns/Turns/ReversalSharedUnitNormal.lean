import Turns.ReversalSharedUbPoly
import Turns.ReversalSharedUnitPre

/-!
# Exact rescaling of the six equations for a unit E

Put Z = θ² and divide r, y, i by θ³, θ² and θ⁶. Every monomial
has weighted degree b + 2j with j nonnegative, where b equals 2, 4
or 6 depending on the equation. Dividing by θᵇ thus produces a
polynomial in the new coordinates. The alignment test checks the
minimum degree and the parity simultaneously.
-/
namespace Turns.Reversal.Shared.Ux.Jet
variable {K : Type*} [NormedField K]

def degree (m : Mon) : ℕ := m.t + 3*m.r + 2*m.y + 6*m.i
def scaled (b : ℕ) (m : Mon) : Mon := {m with t := (degree m - b)/2}
def aligned (b : ℕ) (m : Mon) : Bool := decide (degree m = b + 2*(scaled b m).t)

def normal (x : X K) : X K :=
  ⟨x.e, x.t^2, x.r/x.t^3, x.y/x.t^2, x.i/x.t^6⟩

private theorem normal_mon {b : ℕ} {m : Mon} (x : X K) (ht : x.t ≠ 0)
    (ha : aligned b m = true) :
    x.t^b * (scaled b m).eval (normal x) = m.eval x := by
  have he : degree m = b + 2*(scaled b m).t := of_decide_eq_true ha
  have hp : x.t^b * (x.t^2)^(scaled b m).t =
      x.t^m.t * (x.t^3)^m.r * (x.t^2)^m.y * (x.t^6)^m.i := by
    rw [← pow_mul, ← pow_add, ← he, degree]
    simp only [pow_add,pow_mul]
  change x.t^b * ((m.c:K) * (x.e ^ m.e * (x.t^2)^(scaled b m).t *
    (x.r/x.t^3)^m.r * (x.y/x.t^2)^m.y * (x.i/x.t^6)^m.i)) = _
  rw [show x.t^b * ((m.c:K) * (x.e ^ m.e * (x.t^2)^(scaled b m).t *
    (x.r/x.t^3)^m.r * (x.y/x.t^2)^m.y * (x.i/x.t^6)^m.i)) =
    (m.c:K) * (x.e ^ m.e * (x.t^b * (x.t^2)^(scaled b m).t) *
    (x.r/x.t^3)^m.r * (x.y/x.t^2)^m.y * (x.i/x.t^6)^m.i) by ac_rfl, hp]
  simp only [Mon.eval,Mon.bare,div_pow]
  field_simp

theorem normal_eval {b : ℕ} {p : Ub.Poly} (x : X K) (ht : x.t ≠ 0)
    (ha : p.all (aligned b) = true) :
    x.t^b * eval (normal x) (p.map (scaled b)) = eval x p := by
  induction p with
  | nil => simp [eval]
  | cons m p ih =>
    rw [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨hm,hp⟩ := ha
    rw [List.map_cons, Ub.eval_cons, mul_add, normal_mon x ht hm, ih hp, Ub.eval_cons]

theorem normal_zero {b : ℕ} {p : Ub.Poly} (x : X K) (ht : x.t ≠ 0)
    (ha : p.all (aligned b) = true) (h : eval x p = 0) :
    eval (normal x) (p.map (scaled b)) = 0 := by
  exact (mul_eq_zero.mp ((normal_eval x ht ha).trans h)).resolve_left (pow_ne_zero b ht)

structure Equations (x : X K) : Prop where
  sixth : eval x (L6.map (scaled 2)) = 0
  eighth : eval x (L8.map (scaled 4)) = 0
  tenth : eval x (L10.map (scaled 6)) = 0
  twelfth : eval x (L12.map (scaled 6)) = 0
  fourteenth : eval x (L14.map (scaled 6)) = 0
  sixteenth : eval x (L16.map (scaled 6)) = 0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 20000000 in
theorem equations {x : X K} (ht : x.t ≠ 0) (h : ShortScaled x) : Equations (normal x) :=
  ⟨normal_zero x ht (by decide +kernel) h.sixth,
   normal_zero x ht (by decide +kernel) h.eighth,
   normal_zero x ht (by decide +kernel) h.tenth,
   normal_zero x ht (by decide +kernel) h.twelfth,
   normal_zero x ht (by decide +kernel) h.fourteenth,
   normal_zero x ht (by decide +kernel) h.sixteenth⟩

end Turns.Reversal.Shared.Ux.Jet
