import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
open Filter Topology
namespace Comparison
noncomputable section
def step (H L x : ℝ) := x + (H-x)*(L-x)/(H+L-2*x)
def w (H L V : ℝ) : ℕ → ℝ
| 0 => V
| m+1 => step H L (w H L V m)
def W (H L V k : ℝ) := (H+L)/2 - ((H+L)/2-V)/k
def z (H L x : ℝ) := (L-x)/(H-x)
variable {H L V x k : ℝ}
theorem gap (h : L < H) (hx : x < L) :
    0 < L-step H L x ∧ L-step H L x ≤ (L-x)/2 := by
  have d : 0 < H+L-2*x := by linarith
  have e : L-step H L x = (L-x)^2/(H+L-2*x) := by
    unfold step
    rw [eq_div_iff d.ne', sub_mul, add_mul, div_mul_cancel₀ _ d.ne']
    ring
  rw [e]
  exact ⟨div_pos (sq_pos_of_pos (by linarith)) d, (div_le_iff₀ d).mpr
    (by nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hx)])⟩
theorem below (h : L < H) (v : V < L) (m : ℕ) : w H L V m < L := by
  induction m with
  | zero => exact v
  | succ m ih => exact sub_pos.mp (gap h ih).1
theorem odds (h : L < H) (v : V < L) (m : ℕ) :
    z H L (w H L V m) = z H L V ^ (2^m) := by
  induction m with
  | zero => simp [w]
  | succ m ih =>
    rw [pow_succ, pow_mul, ← ih, w]
    generalize he : w H L V m = y
    have a := below h v m
    rw [he] at a
    have b : 0 < H-y := by linarith
    have c : 0 < H+L-2*y := by linarith
    have d : 0 < H-step H L y := by linarith [(gap h a).1]
    unfold z
    rw [div_pow, div_eq_div_iff d.ne' (pow_ne_zero 2 b.ne')]
    unfold step
    apply mul_left_cancel₀ c.ne'
    rw [← mul_assoc (H+L-2*y) (L-_), mul_left_comm (H+L-2*y) ((L-y)^2)]
    simp only [mul_sub (H+L-2*y) L, mul_sub (H+L-2*y) H, mul_add (H+L-2*y) y, mul_div_cancel₀ _ c.ne']
    ring
theorem limit (h : L < H) (v : V < L) : Tendsto (w H L V) atTop (𝓝 L) := by
  have b (m : ℕ) : L-w H L V m ≤ (L-V)*(1/2:ℝ)^m := by
    induction m with
    | zero => simp [w]
    | succ m ih =>
      rw [w,pow_succ]
      linarith [(gap h (below h v m)).2]
  have t := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1)
  have u : Tendsto (fun m : ℕ => L-(L-V)*(1/2:ℝ)^m) atTop (𝓝 L) := by
    simpa using (tendsto_const_nhds (x := L)).sub (t.const_mul (L-V))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le u tendsto_const_nhds
    (fun m => by linarith [b m]) (fun m => (below h v m).le)
theorem finiteTest (h : L < H) (v : V < L) (hk : 0 < k) (m : ℕ) :
    w H L V m < W H L V k ↔
    (H+L-2*V)*(1-z H L V^(2^m)) < k*(H-L)*(1+z H L V^(2^m)) := by
  rw [← odds h v m]
  have b : 0 < H-w H L V m := by linarith [below h v m]
  unfold W z
  field_simp
  constructor <;> intro t <;> nlinarith
theorem strictTest (hk : 0 < k) :
    L < W H L V k ↔ 2*(L-V) < (k-1)*(H-L) := by
  unfold W
  field_simp
  constructor <;> intro t <;> linarith
theorem everyFinite (h : L < H) (v : V < L) (hk : 0 < k) :
    (∀ m, w H L V m < W H L V k) ↔ 2*(L-V) ≤ (k-1)*(H-L) := by
  have e : L ≤ W H L V k ↔ 2*(L-V) ≤ (k-1)*(H-L) := by
    unfold W
    field_simp
    constructor <;> intro t <;> linarith
  exact ⟨fun a => e.mp (le_of_tendsto (limit h v) (Eventually.of_forall fun m => (a m).le)),
    fun a m => (below h v m).trans_le (e.mpr a)⟩
end
end Comparison
#print axioms Comparison.everyFinite
#print axioms Comparison.strictTest
#print axioms Comparison.finiteTest

namespace Comparison
theorem threeRatio {H L : ℝ} (l : 0 < L) (h : L < H) :
    L < W H L (H*L/(H+L)) 3 ↔ Real.sqrt 2 < H/L := by
  have hp : 0 < H := l.trans h
  rw [strictTest (by norm_num), Real.sqrt_lt (by norm_num) (by positivity : 0 ≤ H/L)]
  have d : 0 < H+L := by linarith
  field_simp
  constructor <;> intro a <;> nlinarith
end Comparison
#print axioms Comparison.threeRatio
#print axioms Comparison.limit
#print axioms Comparison.odds
