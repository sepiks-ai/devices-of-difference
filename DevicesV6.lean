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
/-! # Devices of Difference, v6
Formal proofs accompanying Paul G. Harrald’s manuscript. Lean 4.24.0 and mathlib v4.24.0.
See V6_Lean_Report.md for the correspondence to the paper. -/

/-! ## Main -/
/- Devices of Difference, version 6. Ordered pairs are summed over a finite alphabet. -/
namespace Devices
noncomputable section
open Finset
variable {I X : Type} [Fintype I]

def avg (q p : I → ℝ) (f : I → I → ℝ) : ℝ :=
  ∑ i, ∑ j, q i * p j * f i j

def gap (u : X → X → ℝ) (s : X) (a b : X) :=
  u a b + u b a - u s a - u s b

def delta (u : X → X → ℝ) (s : X) (p q : I → ℝ) (x : I → I → X) (e : ℝ) :=
  (1-e)*(avg q p (fun i j => u (x i j) s) - u s s) +
  e*(avg q q (fun i j => u (x i j) (x j i)) - avg q p (fun i j => u s (x i j)))

def B (u : X → X → ℝ) (s : X) (q : I → ℝ) (x : I → I → X) :=
  (1/2 : ℝ)*avg q q (fun i j => gap u s (x i j) (x j i))
def N (u : X → X → ℝ) (s : X) (p q : I → ℝ) (x : I → I → X) :=
  ∑ i, ∑ j, q i * (q j-p j) * (u s (x i j) - u s s)
def K (u : X → X → ℝ) (s : X) (p q : I → ℝ) (x : I → I → X) :=
  avg q p (fun i j => u s s - u (x i j) s)

lemma norm (p q : I → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (v : ℝ) :
    avg q p (fun _ _ => v) = v := by
  unfold avg
  simp only [← sum_mul, ← mul_sum, hp,hq,one_mul,mul_one]

lemma sub (p q : I → ℝ) (f g : I → I → ℝ) :
    avg q p (fun i j => f i j - g i j) = avg q p f - avg q p g := by
  simp only [avg,mul_sub,sum_sub_distrib]

lemma rev (q : I → ℝ) (f : I → I → ℝ) :
    avg q q (fun i j => f j i) = avg q q f := by
  unfold avg
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

variable (u : X → X → ℝ) (s : X) (p q : I → ℝ) (x : I → I → X)

lemma B_eq : B u s q x = avg q q (fun i j => u (x i j) (x j i)) -
    avg q q (fun i j => u s (x i j)) := by
  let f := fun i j => u (x i j) (x j i) - u s (x i j)
  have h : avg q q (fun i j => gap u s (x i j) (x j i)) =
      avg q q f + avg q q (fun i j => f j i) := by
    simp only [avg, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    unfold gap f
    ring
  unfold B
  rw [h,rev q f]
  dsimp [f]
  rw [sub q q (fun i j => u (x i j) (x j i)) (fun i j => u s (x i j))]
  ring

theorem proposition1 (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) (e : ℝ) :
    delta u s p q x e = e*(B u s q x + N u s p q x) - (1-e)*K u s p q x := by
  have hn : N u s p q x =
      avg q q (fun i j => u s (x i j) - u s s) -
      avg q p (fun i j => u s (x i j) - u s s) := by
    simp only [N,avg,mul_sub,sub_mul,sum_sub_distrib]
    ring
  rw [sub q q (fun i j => u s (x i j)) (fun _ _ => u s s),
      sub p q (fun i j => u s (x i j)) (fun _ _ => u s s),
      norm q q hq hq,norm p q hp hq] at hn
  unfold delta K
  rw [B_eq,hn,sub p q (fun _ _ => u s s) (fun i j => u (x i j) s),norm p q hp hq]
  ring

def Invades (d : ℝ → ℝ) := ∃ r : ℝ, 0 < r ∧ ∀ e : ℝ, 0 < e → e < r → 0 < d e

lemma rare (b k : ℝ) (hk : 0 ≤ k) :
    Invades (fun e => e*b-(1-e)*k) ↔ k = 0 ∧ 0 < b := by
  constructor
  · rintro ⟨r,hr,h⟩
    have hs : k = 0 := by
      by_contra hn
      have hkp : 0 < k := lt_of_le_of_ne hk (Ne.symm hn)
      let e := min (r/2) (k/(|b+k|+1))
      have he : 0 < e := by unfold e; positivity
      have he1 : e < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have he2 : e*(|b+k|+1) ≤ k := (le_div_iff₀ (by positivity : 0 < |b+k|+1)).mp (min_le_right _ _)
      have h3 := mul_le_mul_of_nonneg_left (le_abs_self (b+k)) he.le
      linarith [h e he he1]
    refine ⟨hs, ?_⟩
    subst k
    have h1 := h (r/2) (by linarith) (by linarith)
    simp only [mul_zero,sub_zero] at h1
    exact pos_of_mul_pos_right h1 (by positivity)
  · rintro ⟨rfl,hb⟩
    exact ⟨1,one_pos,fun e he _ => by simp only [mul_zero,sub_zero]; exact mul_pos he hb⟩


lemma fixed (hp : ∑ i, p i = 1) (h0 : ∀ i, 0 ≤ p i)
    (hs : ∀ a, u a s ≤ u s s) :
    Invades (delta u s p p x) ↔ K u s p p x = 0 ∧ 0 < B u s p x := by
  have eq : delta u s p p x = fun e => e*B u s p x - (1-e)*K u s p p x := by
    funext e
    rw [proposition1 u s p p x hp hp]
    simp [N]
  rw [eq,rare]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (h0 i) (h0 j)) (sub_nonneg.mpr (hs _))

theorem theorem1 (hp : ∑ i, p i = 1) (h0 : ∀ i, 0 ≤ p i)
    (hs : ∀ a, u a s ≤ u s s) (i j : I) (ne : i ≠ j) (hi : 0 < p i) (hj : 0 < p j) :
    (∃ y, Invades (delta u s p p y)) ↔
    ∃ a b, u a s = u s s ∧ u b s = u s s ∧ 0 < gap u s a b := by
  classical
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨hk,hb⟩ := (fixed u s p y hp h0 hs).mp hy
    have best (r t : I) (hr : 0 < p r) (ht : 0 < p t) : u (y r t) s = u s s := by
      have nn (m n : I) := mul_nonneg (mul_nonneg (h0 m) (h0 n))
          (sub_nonneg.mpr (hs (y m n)))
      unfold K avg at hk
      have hrow := (sum_eq_zero_iff_of_nonneg (fun m _ => sum_nonneg (fun n _ => nn m n))).mp hk r (mem_univ _)
      have hcell := (sum_eq_zero_iff_of_nonneg (fun n _ => nn r n)).mp hrow t (mem_univ _)
      exact (sub_eq_zero.mp ((mul_eq_zero.mp hcell).resolve_left (mul_pos hr ht).ne')).symm
    by_contra hn
    apply (not_le.mpr hb)
    unfold B avg
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    apply sum_nonpos; intro r _
    apply sum_nonpos; intro t _
    rcases (h0 r).eq_or_lt with h|hr
    · simp [← h]
    rcases (h0 t).eq_or_lt with h|ht
    · simp [← h]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_pos hr ht).le
      (le_of_not_gt fun hg => hn ⟨_,_,best r t hr ht,best t r ht hr,hg⟩)
  · rintro ⟨a,b,ha,hb,hg⟩
    let y := fun r t => if r = i ∧ t = j then a else if r = j ∧ t = i then b else s
    refine ⟨y, (fixed u s p y hp h0 hs).mpr ⟨?_,?_⟩⟩
    · apply sum_eq_zero; intro r _
      apply sum_eq_zero; intro t _
      dsimp [y]; split_ifs <;> simp [ha,hb]
    · have nn (r t : I) : 0 ≤ p r*p t*gap u s (y r t) (y t r) := by
        apply mul_nonneg (mul_nonneg (h0 r) (h0 t))
        by_cases h : r = i ∧ t = j
        · obtain ⟨rfl,rfl⟩ := h
          simpa [y,ne,Ne.symm ne] using hg.le
        by_cases g : r = j ∧ t = i
        · obtain ⟨rfl,rfl⟩ := g
          simp [y,ne,Ne.symm ne,gap]; unfold gap at hg; linarith
        have h' : ¬ (t = j ∧ r = i) := fun z => h z.symm
        have g' : ¬ (t = i ∧ r = j) := fun z => g z.symm
        simp [y,h,g,h',g',gap]
      apply mul_pos (by positivity)
      apply sum_pos' (fun r _ => sum_nonneg fun t _ => nn r t)
      refine ⟨i,mem_univ _,sum_pos' (fun t _ => nn i t) ⟨j,mem_univ _,?_⟩⟩
      simpa [y,ne,Ne.symm ne] using mul_pos (mul_pos hi hj) hg

theorem criticalShare (F L w e : ℝ) (hf : 0 < F) (hl : 0 < L) (hw : 0 < w) :
    0 < w*(e*F-(1-e)*L) ↔ L/(F+L) < e := by
  rw [mul_pos_iff_of_pos_left hw,div_lt_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith
end
end Devices

/-! ## Pair -/
namespace Devices
open Finset
noncomputable section
variable {I X : Type} [Fintype I]
def switch [DecidableEq I] (s a b : X) (i j r t : I) :=
  if r=i ∧ t=j then a else if r=j ∧ t=i then b else s

lemma pairSum [DecidableEq I] (p : I → ℝ) (f : I → I → ℝ) (i j : I) (ne : i ≠ j)
    (zero : ∀ r t, ¬(r=i ∧ t=j) → ¬(r=j ∧ t=i) → f r t = 0) :
    avg p p f = p i*p j*(f i j + f j i) := by
  have h (r t : I) : f r t =
      (if r=i then if t=j then f i j else 0 else 0) +
      (if r=j then if t=i then f j i else 0 else 0) := by
    by_cases h : r=i ∧ t=j
    · obtain ⟨rfl,rfl⟩ := h; simp [ne]
    by_cases k : r=j ∧ t=i
    · obtain ⟨rfl,rfl⟩ := k; simp [Ne.symm ne]
    rw [zero r t h k]; split_ifs <;> simp_all
  unfold avg
  conv_lhs =>
    arg 2;ext r
    arg 2;ext t
    rw [h r t]
  simp [mul_add,sum_add_distrib,mul_ite]
  ring_nf; simp

theorem pairDelta [DecidableEq I] (p : I → ℝ) (hp : ∑ i, p i = 1) (u : X → X → ℝ)
    (s a b : X) (i j : I) (ne : i ≠ j) (e : ℝ) :
    delta u s p p (switch s a b i j) e =
    p i*p j*(e*gap u s a b-(1-e)*(2*u s s-u a s-u b s)) := by
  let x := switch s a b i j
  have h : ∀ r t, ¬(r=i ∧ t=j) → ¬(r=j ∧ t=i) → x r t = s := by
    intro r t g k; simp [x,switch,g,k]
  have hb := pairSum p (fun r t => gap u s (x r t) (x t r)) i j ne (by
    intro r t g k
    dsimp only
    rw [h r t g k,h t r (fun a => k a.symm) (fun a => g a.symm)]
    unfold gap;ring)
  have hk := pairSum p (fun r t => u s s - u (x r t) s) i j ne (by
    intro r t g k; dsimp only; rw [h r t g k,sub_self])
  have hi : x i j = a := by simp [x,switch]
  have hj : x j i = b := by simp [x,switch,Ne.symm ne]
  change delta u s p p x e = _
  rw [proposition1 u s p p x hp hp]
  unfold B K
  simp only [hb,hk,hi,hj]
  simp [N,gap]; ring

/-- D and E are the two conditional laws. The hypotheses l and r state
linearity along the two admissible reweightings, on both arguments. -/
theorem conditional [DecidableEq I] (p : I → ℝ) (hp : ∑ i, p i = 1)
    (u : X → X → ℝ) (s D E a b : X) (η : ℝ) (_hη : 0 < η)
    (neA : a ≠ s) (best : ∀ t, u t s ≤ u s s)
    (ess : ∀ t, t ≠ s → u t s = u s s → u t t < u s t)
    (l : ∀ t, u a t = u s t + η*(u D t-u E t))
    (m : ∀ t, u b t = u s t - η*(u D t-u E t))
    (r : ∀ t, u t a = u t s + η*(u t D-u t E))
    (n : ∀ t, u t b = u t s - η*(u t D-u t E))
    (i j : I) (ne : i ≠ j) (e : ℝ) :
    u D D + u E E < u D E + u E D ∧
    delta u s p p (switch s a b i j) e =
      2*e*p i*p j*η^2*(u D E+u E D-u D D-u E E) := by
  have ha : u a s = u s s := by linarith [l s,m s,best a,best b]
  have hb : u b s = u s s := by linarith [l s,m s,best a,best b]
  have h := ess a neA ha
  rw [l a,r D,r E] at h
  constructor
  · apply lt_of_mul_lt_mul_left _ (sq_nonneg η)
    linarith [l s]
  · rw [pairDelta p hp u s a b i j ne,ha,hb]
    unfold gap
    rw [l b,m a,n D,n E,r D,r E]
    ring
end
end Devices

/-! ## Matrix -/
namespace Devices
noncomputable section
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def mix (A : J → J → ℝ) (x y : J → ℝ) := avg x y A
def prob (x : J → ℝ) := (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1
def coeff (A : J → J → ℝ) (a b : J) := A a b + A b a - A a a - A b b

lemma linear (A : J → J → ℝ) (s z : J → ℝ) (a b : ℝ) :
    mix A (fun i => s i+a*z i) (fun j => s j+b*z j) =
    mix A s s + a*mix A z s + b*mix A s z + a*b*mix A z z := by
  simp only [mix,avg,mul_sum,← sum_add_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

lemma weighted (p : I → ℝ) (hp : ∑ i, p i = 1) (t : I → I → ℝ)
    (ht : avg p p t = 0) (a b : ℝ) :
    avg p p (fun i j => a+t i j*b) = a := by
  calc
    _ = avg p p (fun _ _ => a) + avg p p t*b := by
      simp only [avg,← sum_add_distrib,sum_mul]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      ring
    _ = a := by rw [norm p p hp hp,ht]; ring

lemma perturb (A : J → J → ℝ) (s z : J → ℝ) (p : I → ℝ)
    (hp : ∑ i, p i = 1) (t : I → I → ℝ) (ht : avg p p t = 0) (e : ℝ) :
    delta (mix A) s p p (fun i j a => s a + t i j * z a) e =
      e * avg p p (fun i j => t i j * t j i) * mix A z z := by
  have left (a : ℝ) : mix A (fun i => s i+a*z i) s = mix A s s + a*mix A z s := by
    simpa using linear A s z a 0
  have right (a : ℝ) : mix A s (fun i => s i+a*z i) = mix A s s + a*mix A s z := by
    simpa using linear A s z 0 a
  unfold delta
  simp only [left,right,weighted p hp t ht,linear]
  have ht' : avg p p (fun i j => t j i) = 0 := (rev p t).trans ht
  have calc1 : avg p p (fun i j => mix A s s + t i j * mix A z s + t j i * mix A s z +
      t i j * t j i * mix A z z) = avg p p (fun _ _ => mix A s s) +
      avg p p t * mix A z s + avg p p (fun i j => t j i)*mix A s z +
      avg p p (fun i j => t i j * t j i)*mix A z z := by
    simp only [avg,sum_mul,← sum_add_distrib]
    apply sum_congr rfl; intro i _
    apply sum_congr rfl; intro j _
    ring
  rw [calc1,norm p p hp hp,ht,ht']
  ring

lemma avgpos (p : I → ℝ) (hp : prob p) (f : I → I → ℝ) (i j : I)
    (hi : 0 < p i) (hj : 0 < p j) (h : f i j ≠ 0) :
    0 < avg p p (fun r t => f r t*f r t) := by
  have nn (r t : I) := mul_nonneg (mul_nonneg (hp.1 r) (hp.1 t)) (mul_self_nonneg (f r t))
  exact sum_pos' (fun r _ => sum_nonneg (fun t _ => nn r t))
    ⟨i,mem_univ _,sum_pos' (fun t _ => nn i t) ⟨j,mem_univ _,mul_pos (mul_pos hi hj)
    (mul_self_pos.mpr h)⟩⟩

def pure [DecidableEq J] (i : J) (j : J) : ℝ := if j=i then 1 else 0

lemma shift [DecidableEq J] (A : J → J → ℝ) (a b : J) (d : ℝ) :
    mix A (fun j => d*(pure a j-pure b j)) (fun j => d*(pure a j-pure b j)) =
    -d^2 * coeff A a b := by
  simp [mix,avg,pure,mul_sub,sub_mul,sum_sub_distrib,ite_mul,mul_ite,coeff]
  ring

lemma shiftProb [DecidableEq J] (s : J → ℝ) (hs : prob s) (a b : J) (d t : ℝ)
    (ha : d ≤ s a) (hb : d ≤ s b) (hd : 0 ≤ d) (ht : |t| ≤ 1) :
    prob (fun j => s j+t*(d*(pure a j-pure b j))) := by
  constructor
  · intro j
    obtain ⟨h1,h2⟩ := abs_le.mp ht
    have := hs.1 j
    dsimp only [pure]
    split_ifs <;> subst_vars <;> nlinarith
  · simp [pure,sum_add_distrib,← mul_sum,sum_sub_distrib,hs.2]

lemma profiles (p : I → ℝ) (hp : prob p) (i j : I) (ne : i ≠ j)
    (hi : 0 < p i) (hj : 0 < p j) (c : ℝ) (hc : c ≠ 0) :
    ∃ t : I → I → ℝ, avg p p t = 0 ∧ (∀ r l, |t r l| ≤ 1) ∧
      avg p p (fun r l => t r l*t l r)*c < 0 := by
  classical
  have bound (r : I) : p r ≤ 1 := le_trans (single_le_sum (f := p) (fun a _ => hp.1 a) (mem_univ r)) hp.2.le
  rcases lt_or_gt_of_ne hc with h|h
  · let f := fun r => if r=i then p j else if r=j then -p i else 0
    have h0 : ∑ r, p r*f r = 0 := by
      have hh (r : I) : f r = pure i r*p j - pure j r*p i := by
        dsimp [f,pure]; split_ifs <;> subst_vars <;> simp_all
      simp [hh,pure,mul_sub,sum_sub_distrib,ite_mul,mul_ite]; ring
    have hf (r : I) : |f r| ≤ 1 := by
      dsimp [f]; split_ifs <;> simp [abs_of_pos hi,abs_of_pos hj,bound]
    let t := fun r l => f r*f l
    refine ⟨t,?_,fun r l => ?_,?_⟩
    · unfold avg
      have eq (r l : I) : p r*p l*t r l = p r*f r*(p l*f l) := by dsimp [t]; ring
      simp [eq,← mul_sum,h0]
    · dsimp [t]; rw [abs_mul]
      simpa using mul_le_mul (hf r) (hf l) (abs_nonneg _) zero_le_one
    · have eq (r l : I) : t r l*t l r = t r l*t r l := by dsimp [t]; ring
      simp_rw [eq]
      exact mul_neg_of_pos_of_neg (avgpos p hp t i i hi hi (by simp [t,f,hj.ne'])) h
  · let t := fun r l => pure i r*pure j l - pure j r*pure i l
    refine ⟨t,?_,fun r l => ?_,?_⟩
    · simp [avg,t,pure,mul_sub,sum_sub_distrib,mul_ite]; ring
    · dsimp [t,pure]; split_ifs <;> norm_num
    · have eq (r l : I) : t r l*t l r = -(t r l*t r l) := by dsimp [t]; ring
      have hpos := avgpos p hp t i j hi hj (by simp [t,pure,ne])
      simp_rw [eq]
      simp only [avg,mul_neg,sum_neg_distrib]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos hpos) h

def preserved (p : I → ℝ) (s : J → ℝ) (x : I → I → J → ℝ) :=
  (∀ i j, prob (x i j)) ∧ ∀ a, avg p p (fun i j => x i j a) = s a

theorem suff (A : J → J → ℝ) (s : J → ℝ) (hs : prob s)
    (p : I → ℝ) (hp : prob p) (i j : I) (ne : i ≠ j)
    (hi : 0 < p i) (hj : 0 < p j) (a b : J) (_ha : 0 < s a)
    (_hb : 0 < s b) (hc : coeff A a b ≠ 0)
    (d : ℝ) (hd : 0 < d) (da : d ≤ s a) (db : d ≤ s b) :
    ∃ x, preserved p s x ∧ Invades (delta (mix A) s p p x) := by
  classical
  obtain ⟨t,ht,hbnd,hneg⟩ := profiles p hp i j ne hi hj _ hc
  let z := fun l => d*(pure a l-pure b l)
  refine ⟨fun r l m => s m+t r l*z m,⟨fun r l => shiftProb s hs a b d _ da db hd.le (hbnd r l),
    fun m => weighted p hp.2 t ht _ _⟩,1,one_pos,?_⟩
  intro e he _
  rw [perturb A s z p hp.2 t ht e,show mix A z z = _ from shift A a b d]
  convert mul_pos (mul_pos he (pow_pos hd 2)) (neg_pos.mpr hneg) using 1
  ring

def joint (p : I → ℝ) (x : I → I → J → ℝ) (a b : J) :=
  avg p p (fun i j => x i j a*x j i b)

lemma expand (p : I → ℝ) (A : J → J → ℝ) (x y : I → I → J → ℝ) :
    avg p p (fun i j => mix A (x i j) (y j i)) =
    ∑ a, ∑ b, avg p p (fun i j => x i j a*y j i b)*A a b := by
  simp only [avg,mix,mul_sum,sum_mul,← mul_assoc]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
    arg 2; ext a
    rw [sum_comm]
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext a
    rw [sum_comm]

lemma fixedCross (p : I → ℝ) (s : J → ℝ) (A : J → J → ℝ)
    (x : I → I → J → ℝ) (hx : preserved p s x) :
    avg p p (fun i j => mix A (x i j) s) = mix A s s := by
  rw [expand p A x (fun _ _ => s)]
  have eq (a b : J) : avg p p (fun i j => x i j a*s b) = s a*s b := by
    have h := congrArg (fun z => z*s b) (hx.2 a)
    simpa only [avg,sum_mul,mul_assoc] using h
  simp only [eq]; rfl

omit [Fintype J] in
lemma symmetry (p : I → ℝ) (x : I → I → J → ℝ) (a b : J) :
    joint p x a b = joint p x b a := by
  unfold joint
  rw [← rev p (fun i j => x i j b*x j i a)]
  congr 1; funext i j; ring

lemma marginal (p : I → ℝ) (s : J → ℝ) (x : I → I → J → ℝ)
    (hx : preserved p s x) (a : J) : ∑ b, joint p x a b = s a := by
  unfold joint avg
  rw [sum_comm]
  conv_lhs =>
    arg 2; ext i
    rw [sum_comm]
  simp only [← mul_sum, (hx.1 _ _).2, mul_one]
  exact hx.2 a

lemma payoff (A Q : J → J → ℝ) (s : J → ℝ) (hs : prob s)
    (sym : ∀ a b, Q a b = Q b a) (m : ∀ a, ∑ b, Q a b = s a) :
    2*((∑ a, ∑ b, Q a b*A a b)-mix A s s) =
    ∑ a, ∑ b, (Q a b-s a*s b)*coeff A a b := by
  let D := fun a b => Q a b-s a*s b
  have row (a : J) : ∑ b, D a b = 0 := by simp [D,sum_sub_distrib,← mul_sum,hs.2,m]
  have sy (a b : J) : D a b = D b a := by unfold D; rw [sym a b,mul_comm]
  have diag : (∑ a, ∑ b, D a b*A a a) = 0 := by simp [← sum_mul,row]
  have diag' : (∑ a, ∑ b, D a b*A b b) = 0 := by
    rw [sum_comm]; simpa only [fun a b => sy b a] using diag
  have flip : (∑ a, ∑ b, D a b*A b a) = ∑ a, ∑ b, D a b*A a b := by
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro b _
    rw [sy b a]
  have v : (∑ a, ∑ b, Q a b*A a b)-mix A s s =
      ∑ a, ∑ b, D a b*A a b := by simp [D,mix,avg,sub_mul,sum_sub_distrib]
  rw [v]
  change _ = ∑ a, ∑ b, D a b*coeff A a b
  simp only [coeff,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,diag,diag',flip]
  ring

theorem theorem2 (A : J → J → ℝ) (s : J → ℝ) (hs : prob s)
    (p : I → ℝ) (hp : prob p) (i j : I) (ne : i ≠ j)
    (hi : 0 < p i) (hj : 0 < p j) :
    (∃ x, preserved p s x ∧ Invades (delta (mix A) s p p x)) ↔
    ∃ a b, 0 < s a ∧ 0 < s b ∧ coeff A a b ≠ 0 := by
  constructor
  · rintro ⟨x,hx,r,hr,hd⟩
    by_contra hn
    have nn (a b : J) : 0 ≤ joint p x a b :=
      sum_nonneg fun k _ => sum_nonneg fun l _ => mul_nonneg (mul_nonneg (hp.1 k) (hp.1 l))
        (mul_nonneg ((hx.1 k l).1 a) ((hx.1 l k).1 b))
    have bound (a b : J) : joint p x a b ≤ s a := by
      rw [← marginal p s x hx a]
      exact single_le_sum (f := joint p x a) (fun c _ => nn a c) (mem_univ b)
    have eq := payoff A (joint p x) s hs (symmetry p x) (marginal p s x hx)
    have zero (a b : J) : (joint p x a b-s a*s b)*coeff A a b = 0 := by
      rcases (hs.1 a).eq_or_lt with h|ha
      · rw [le_antisymm ((bound a b).trans h.ge) (nn a b),← h]; ring
      rcases (hs.1 b).eq_or_lt with h|hb
      · rw [symmetry p x a b,le_antisymm ((bound b a).trans h.ge) (nn b a),← h]; ring
      exact mul_eq_zero.mpr (Or.inr (Classical.byContradiction fun hh => hn ⟨a,b,ha,hb,hh⟩))
    simp only [zero,sum_const_zero] at eq
    have mm : avg p p (fun a b => mix A (x a b) (x b a)) = mix A s s := by
      rw [expand p A x x]
      unfold joint at eq
      linarith
    have rm : avg p p (fun a b => mix A s (x a b)) = mix A s s := by
      let T := fun a b => A b a
      have swap (z : J → ℝ) : mix A s z = mix T z s := by
        unfold mix avg
        rw [sum_comm]
        apply sum_congr rfl; intro a _
        apply sum_congr rfl; intro b _
        unfold T; ring
      simp_rw [swap]
      exact fixedCross p s T x hx
    have neg := hd (r/2) (by positivity) (by linarith)
    unfold delta at neg
    rw [mm,rm,fixedCross p s A x hx] at neg
    linarith
  · rintro ⟨a,b,ha,hb,hc⟩
    exact suff A s hs p hp i j ne hi hj a b ha hb hc _ (lt_min ha hb)
      (min_le_left _ _) (min_le_right _ _)
end
end Devices

/-! ## Ordered -/
namespace Devices
noncomputable section
open Finset
variable {J : Type} [Fintype J] [LinearOrder J]
theorem proposition2 (A Q : J → J → ℝ) (s : J → ℝ) (hs : prob s)
    (sym : ∀ a b, Q a b = Q b a) (m : ∀ a, ∑ b, Q a b = s a) :
    (∑ a, ∑ b, Q a b*A a b)-mix A s s =
      ∑ a, ∑ b, if a < b then (Q a b-s a*s b)*coeff A a b else 0 := by
  let f := fun a b => (Q a b-s a*s b)*coeff A a b
  let g := fun a b => if a < b then f a b else 0
  have e (a b : J) : f a b = g a b+g b a := by
    rcases lt_trichotomy a b with h|h|h
    · simp [g,h,not_lt.mpr h.le]
    · subst b;simp [g,f,coeff]
    · simp only [g,if_pos h,if_neg (not_lt.mpr h.le),zero_add]
      unfold f coeff;rw [sym a b];ring
  have t := payoff A Q s hs sym m
  change _ = ∑ a, ∑ b, f a b at t
  have flip : (∑ a, ∑ b, g b a) = ∑ a, ∑ b, g a b := sum_comm
  simp only [e,sum_add_distrib,flip] at t
  change _ = ∑ a, ∑ b, g a b
  linarith
end
end Devices

/-! ## Local -/
namespace Devices
open Finset
noncomputable section
variable {J I : Type} [Fintype J] [Fintype I]

theorem smallInvader (A : J → J → ℝ) (s : J → ℝ) (hs : prob s)
    (p : I → ℝ) (hp : prob p) (i j : I) (ne : i ≠ j)
    (hi : 0 < p i) (hj : 0 < p j) (a b : J) (ha : 0 < s a)
    (hb : 0 < s b) (hc : coeff A a b ≠ 0) (r : ℝ) (hr : 0 < r) :
    ∃ x, preserved p s x ∧ (∀ k l m, |x k l m - s m| < r) ∧
      0 < (joint p x a b-s a*s b)*coeff A a b ∧
      ∀ ε : ℝ, 0 < ε → 0 < delta (mix A) s p p x ε := by
  classical
  have ab : a ≠ b := by intro he;subst b;apply hc;unfold coeff;ring
  let d := min (r/2) (min (s a) (s b))
  have hd : 0 < d := lt_min (by positivity) (lt_min ha hb)
  have dr : d < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have da : d ≤ s a := le_trans (min_le_right _ _) (min_le_left _ _)
  have db : d ≤ s b := le_trans (min_le_right _ _) (min_le_right _ _)
  obtain ⟨t,ht,hbnd,hneg⟩ := profiles p hp i j ne hi hj _ hc
  let z := fun l => d*(pure a l-pure b l)
  let x := fun k l m => s m+t k l*z m
  refine ⟨x,⟨fun k l => shiftProb s hs a b d _ da db hd.le (hbnd k l),
    fun m => weighted p hp.2 t ht _ _⟩,?_,?_,?_⟩
  · intro k l m
    have hz : |z m| ≤ d := by
      dsimp [z,pure];split_ifs <;> simp [abs_of_pos hd,hd.le]
    dsimp [x]
    rw [add_sub_cancel_left,abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) (hbnd _ _)) (lt_of_le_of_lt hz dr)
  · have eq : joint p x a b = avg p p (fun _ _ => s a*s b)+avg p p t*(d*s b)-
        avg p p (fun k l => t l k)*(d*s a)-avg p p (fun k l => t k l*t l k)*d^2 := by
      simp only [joint,avg,sum_mul,← sum_sub_distrib,← sum_add_distrib]
      apply sum_congr rfl;intro k _
      apply sum_congr rfl;intro l _
      simp [x,z,pure,ab,Ne.symm ab];ring
    rw [eq,norm p p hp.2 hp.2,rev p t,ht]
    convert mul_pos (neg_pos.mpr hneg) (sq_pos_of_pos hd) using 1
    ring
  · intro e he
    dsimp only [x]
    rw [perturb A s z p hp.2 t ht e,show mix A z z = _ from shift A a b d]
    convert mul_pos (mul_pos he (pow_pos hd 2)) (neg_pos.mpr hneg) using 1
    ring
end
end Devices

/-! ## ESS -/
namespace Devices
noncomputable section
open Finset
variable {J : Type} [Fintype J] {I : Type} [Fintype I]

def ESS (A : J → J → ℝ) (s : J → ℝ) :=
  prob s ∧ (∀ x, prob x → mix A x s ≤ mix A s s) ∧
  ∀ x, prob x → x ≠ s → mix A x s = mix A s s → mix A x x < mix A s x

theorem negative (A : J → J → ℝ) (s z : J → ℝ) (hs : ESS A s)
    (hp : prob (fun i => s i + z i)) (hm : prob (fun i => s i - z i))
    (hz : (fun i => s i + z i) ≠ s) :
    mix A z z < 0 ∧ mix A z s = 0 := by
  have cp := hs.2.1 _ hp
  have cm := hs.2.1 _ hm
  have plus := linear A s z 1 0
  have minus := linear A s z (-1) 0
  have self := linear A s z 1 1
  have cross := linear A s z 0 1
  simp only [one_mul,zero_mul,mul_zero,add_zero,neg_mul,← sub_eq_add_neg] at plus minus self cross
  have eq : mix A (fun i => s i+z i) s = mix A s s := by linarith
  have strict := hs.2.2 _ hp hz eq
  constructor <;> linarith

theorem supported [DecidableEq J] (A : J → J → ℝ) (s : J → ℝ)
    (hs : ESS A s) (a b : J) (ha : 0 < s a) (hb : 0 < s b) (ne : a ≠ b) :
    0 < coeff A a b := by
  let d := min (s a) (s b)
  have hd : 0 < d := lt_min ha hb
  let z := fun j => d*(pure a j-pure b j)
  have h := shiftProb s hs.1 a b d
  have hp : prob (fun j => s j+z j) := by
    simpa only [z,one_mul] using h 1 (min_le_left _ _) (min_le_right _ _) hd.le (by simp)
  have hm : prob (fun j => s j-z j) := by
    simpa only [z,neg_one_mul,← sub_eq_add_neg] using h (-1) (min_le_left _ _) (min_le_right _ _) hd.le (by simp)
  have hz : (fun j => s j+z j) ≠ s := by
    intro he
    have ha' := congrFun he a
    simp [z,pure,ne,hd.ne'] at ha'
  have hn := (negative A s z hs hp hm hz).1
  rw [show mix A z z = _ from shift A a b d] at hn
  exact pos_of_mul_neg_right hn (by nlinarith)

theorem corollary1 (A : J → J → ℝ) (s : J → ℝ) (hs : ESS A s)
    (a b : J) (ha : 0 < s a) (hb : 0 < s b) (nab : a ≠ b)
    (p : I → ℝ) (hp : prob p) (i j : I) (ne : i ≠ j)
    (hi : 0 < p i) (hj : 0 < p j) :
    ∃ x, preserved p s x ∧ Invades (delta (mix A) s p p x) := by
  classical
  exact (theorem2 A s hs.1 p hp i j ne hi hj).mpr
    ⟨a,b,ha,hb,(supported A s hs a b ha hb nab).ne'⟩

/-- With only one resident signal the mutant uses a fair mixture of it and
a second signal. All other labels can be discarded since neither emits them. -/
theorem oneUsed (A : J → J → ℝ) (s z : J → ℝ) (hs : ESS A s)
    (hp : prob (fun i => s i+z i)) (hm : prob (fun i => s i-z i))
    (hz : (fun i => s i+z i) ≠ s) :
    ∃ x : Bool → Bool → J → ℝ, (∀ i j, prob (x i j)) ∧
    Invades (delta (mix A) s (fun b => if b then 0 else 1) (fun _ => 1/2) x) := by
  obtain ⟨hn,he⟩ := negative A s z hs hp hm hz
  let w : Bool → Bool → ℝ := fun i j => if i=j then 0 else if i then -1 else 1
  let y := fun t i j a => s a+(t*w i j)*z a
  have eq (t e : ℝ) :
      delta (mix A) s (fun b : Bool => if b then 0 else 1) (fun _ => 1/2) (y t) e =
      e/2*(t*mix A s z-t^2*mix A z z) := by
    have lin (c : ℝ) : mix A (fun a => s a+c*z a) s = mix A s s := by
      simpa [he] using linear A s z c 0
    have lin' (c : ℝ) : mix A s (fun a => s a+c*z a) = mix A s s+c*mix A s z := by
      simpa using linear A s z 0 c
    simp only [delta,avg,y,lin,lin',linear]
    simp [w,show (univ : Finset Bool) = {true,false} by decide]; ring
  rcases le_total 0 (mix A s z) with h|h
  · refine ⟨y 1,?_,1,one_pos,?_⟩
    · intro i j
      cases i <;> cases j <;> simp [y,w,← sub_eq_add_neg,hp,hm,hs.1]
    · intro e he' _
      rw [eq]; apply mul_pos (by positivity); linarith
  · refine ⟨y (-1),?_,1,one_pos,?_⟩
    · intro i j
      cases i <;> cases j <;> simp [y,w,← sub_eq_add_neg,hp,hm,hs.1]
    · intro e he' _
      rw [eq]; apply mul_pos (by positivity); linarith

theorem allSignals (A : J → J → ℝ) (s : J → ℝ) (hs : ESS A s)
    (a b : J) (ha : 0 < s a) (hb : 0 < s b) (nab : a ≠ b)
    (p : I → ℝ) (hp : prob p) (sz : 2 ≤ Fintype.card I) :
    ∃ q, prob q ∧ ∃ x, (∀ i j, prob (x i j)) ∧ Invades (delta (mix A) s p q x) := by
  classical
  obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun i _ => hp.1 i)).mp
    (show 0 < ∑ i, p i by rw [hp.2];norm_num)
  by_cases h : ∃ j, i ≠ j ∧ 0 < p j
  · obtain ⟨j,nj,hj⟩ := h
    obtain ⟨x,hx,e⟩ := corollary1 A s hs a b ha hb nab p hp i j nj hi hj
    exact ⟨p,hp,x,hx.1,e⟩
  have e (j : I) : p j = pure i j := by
    have zz (k : I) (hn : k ≠ i) : p k = 0 := le_antisymm
      (le_of_not_gt fun g => h ⟨k,Ne.symm hn,g⟩) (hp.1 _)
    by_cases g : j=i
    · subst j
      have eq := hp.2
      rw [sum_eq_single i (fun k _ => zz k) (by simp)] at eq
      simp [eq,pure]
    simp [zz j g,pure,g]
  have nt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp sz
  obtain ⟨j,nj⟩ := exists_ne i
  let d := min (s a) (s b)
  have hd : 0 < d := lt_min ha hb
  let z := fun k => d*(pure a k-pure b k)
  have h0 := shiftProb s hs.1 a b d
  have h1 : prob (fun j => s j+z j) := by
    simpa only [z,one_mul] using h0 1 (min_le_left _ _) (min_le_right _ _) hd.le (by simp)
  have h2 : prob (fun j => s j-z j) := by
    simpa only [z,neg_one_mul,← sub_eq_add_neg] using h0 (-1) (min_le_left _ _) (min_le_right _ _) hd.le (by simp)
  have nz : (fun j => s j+z j) ≠ s := by
    intro g;have u := congrFun g a;simp [z,pure,nab,hd.ne'] at u
  obtain ⟨x,hx,inv⟩ := oneUsed A s z hs h1 h2 nz
  let q := fun k => (pure i k + pure j k)/2
  let f := fun k => decide (k=j)
  have hq : prob q := by
    constructor
    · intro k;dsimp [q,pure];split_ifs <;> norm_num
    · simp [q,div_eq_mul_inv,← sum_mul,sum_add_distrib,pure];norm_num
  refine ⟨q,hq,fun k l => x (f k) (f l),fun k l => hx _ _,?_⟩
  have pe : p = pure i := funext e
  have eq (u : Bool → ℝ) : ∑ k, q k*u (f k) = u false/2+u true/2 := by
    simp [q,pure,div_eq_mul_inv,add_mul,ite_mul,sum_add_distrib,f,Ne.symm nj];ring
  have eqp (u : Bool → ℝ) : ∑ k, p k*u (f k) = u false := by
    simp [pe,pure,ite_mul,f,Ne.symm nj]
  have qq (u : Bool → Bool → ℝ) :
      avg q q (fun k l => u (f k) (f l)) = avg (fun _ => 1/2) (fun _ => 1/2) u := by
    unfold avg
    simp only [mul_assoc,← mul_sum]
    rw [eq (fun v => ∑ l, q l*u v (f l)),eq (u false),eq (u true)]
    simp [show (univ : Finset Bool) = {true,false} by decide];ring
  have qp (u : Bool → Bool → ℝ) :
      avg q p (fun k l => u (f k) (f l)) =
        avg (fun _ => 1/2) (fun b => if b then 0 else 1) u := by
    unfold avg
    simp only [mul_assoc,← mul_sum]
    rw [eq (fun v => ∑ l, p l*u v (f l)),eqp (u false),eqp (u true)]
    simp [show (univ : Finset Bool) = {true,false} by decide];ring
  unfold delta
  simp_rw [qq (fun i j => mix A (x i j) (x j i)),qp (fun i j => mix A (x i j) s),
    qp (fun i j => mix A s (x i j))]
  exact inv
end
end Devices

/-! ## Laws -/
namespace Devices
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {Ω : Type} [MeasurableSpace Ω]

def blend (r : ℝ) (x y : Measure Ω) :=
  ENNReal.ofReal r • x + ENNReal.ofReal (1-r) • y

structure Domain (Ω : Type) [MeasurableSpace Ω] where
  laws : Set (Measure Ω)
  prob : ∀ μ ∈ laws, IsProbabilityMeasure μ
  condition : ∀ μ ∈ laws, ∀ D, MeasurableSet D → μ D ≠ 0 → cond μ D ∈ laws
  convex : ∀ x ∈ laws, ∀ y ∈ laws, ∀ r : ℝ, 0 ≤ r → r ≤ 1 → blend r x y ∈ laws

variable (X : Domain Ω)
abbrev Act := {μ : Measure Ω // μ ∈ X.laws}
def expect (v : Ω × Ω → ℝ) (x y : Act X) := ∫ z, v z ∂(x.val.prod y.val)
def event (x : Act X) (D : Set Ω) := (x.val D).toReal

def affineLaw (f : Act X → ℝ) :=
  ∀ (x y z : Act X) (r : ℝ), 0 ≤ r → r ≤ 1 → z.val = blend r x.val y.val →
    f z = r*f x+(1-r)*f y

lemma eventAffine (D : Set Ω) : affineLaw X (fun x => event X x D) := by
  intro x y z r hr hr1 e
  letI := X.prob _ x.property
  letI := X.prob _ y.property
  dsimp only [event]
  rw [e,blend,Measure.add_apply,Measure.smul_apply,Measure.smul_apply]
  simp only [smul_eq_mul,ENNReal.toReal_add
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top x.val D))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top y.val D)),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal (sub_nonneg.mpr hr1)]

variable (v : Ω × Ω → ℝ)
def defined := ∀ x y : Act X, Integrable v (x.val.prod y.val)

lemma payAffine (hv : defined X v) (t : Act X) :
    affineLaw X (fun x => expect X v x t) ∧ affineLaw X (fun x => expect X v t x) := by
  letI := X.prob _ t.property
  constructor <;> intro x y z r hr hr1 e <;> dsimp only [expect] <;> rw [e,blend]
  · letI := X.prob _ x.property
    letI := X.prob _ y.property
    rw [Measure.add_prod,Measure.prod_smul_left,Measure.prod_smul_left,
      integral_add_measure ((hv x t).smul_measure ENNReal.ofReal_ne_top)
        ((hv y t).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hr1)]
    rfl
  · letI := X.prob _ x.property
    letI := X.prob _ y.property
    rw [Measure.prod_add,Measure.prod_smul_right,Measure.prod_smul_right,
      integral_add_measure ((hv t x).smul_measure ENNReal.ofReal_ne_top)
        ((hv t y).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_ofReal hr,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hr1)]
    rfl

def given (s : Act X) (D : Set Ω) (h : MeasurableSet D) (nz : s.val D ≠ 0) : Act X :=
  ⟨cond s.val D,X.condition _ s.property D h nz⟩

lemma shiftLaw (s d : Act X) (E : Set Ω) (h : MeasurableSet E) (nz : s.val E ≠ 0)
    (nc : s.val Eᶜ ≠ 0) (η : ℝ) (pos : 0 < η) (he : η ≤ event X s E) :
    ∃ a : Act X, ∀ f, affineLaw X f →
      f a = f s+η*(f d-f (given X s E h nz)) := by
  letI := X.prob _ s.property
  let b := event X s E
  have hb : 0 < b := pos.trans_le he
  have bl : b ≤ 1 := by
    have h1 := ENNReal.toReal_mono (measure_ne_top s.val Set.univ)
      (measure_mono (Set.subset_univ E) : s.val E ≤ s.val Set.univ)
    simpa [b,event] using h1
  let e := given X s E h nz
  let t := given X s Eᶜ h.compl nc
  have eq : s.val = blend b e.val t.val := by
    unfold blend
    rw [ENNReal.ofReal_sub _ hb.le, ENNReal.ofReal_one,
      show ENNReal.ofReal b = s.val E from ENNReal.ofReal_toReal (measure_ne_top _ _)]
    have hc := measure_compl h (measure_ne_top s.val E)
    rw [measure_univ] at hc
    rw [← hc]
    ext U _
    rw [Measure.add_apply,Measure.smul_apply,Measure.smul_apply,smul_eq_mul,smul_eq_mul,
      mul_comm (s.val E),mul_comm (s.val Eᶜ)]
    exact (cond_add_cond_compl_eq h s.val).symm
  let y : Act X := ⟨_,X.convex _ d.property _ t.property b hb.le bl⟩
  have le : η/b ≤ 1 := (div_le_one hb).mpr he
  let a : Act X := ⟨_,X.convex _ y.property _ s.property (η/b) (by positivity) le⟩
  refine ⟨a,?_⟩
  intro f hf
  rw [hf y s a _ (by positivity : 0 ≤ η/b) le rfl,hf d t y b hb.le bl rfl,
    hf e t s b hb.le bl eq]
  change _ = _ + η*(f d-f e)
  field_simp
  ring

theorem corollary2 {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∑ i, p i = 1) (i j : I) (ne : i ≠ j) (hi : 0 < p i) (hj : 0 < p j)
    (hv : defined X v) (s : Act X)
    (best : ∀ t, expect X v t s ≤ expect X v s s)
    (ess : ∀ t, t ≠ s → expect X v t s = expect X v s s → expect X v t t < expect X v s t)
    (D E : Set Ω) (hD : MeasurableSet D) (hE : MeasurableSet E) (dis : Disjoint D E)
    (nd : s.val D ≠ 0) (ne' : s.val E ≠ 0)
    (η : ℝ) (pos : 0 < η) (hd : η ≤ event X s D) (he : η ≤ event X s E) :
    let d := given X s D hD nd
    let e := given X s E hE ne'
    let u := expect X v
    let c := u d e+u e d-u d d-u e e
    0 < c ∧ ∃ a b : Act X,
      (∀ U, event X a U = event X s U+η*(event X d U-event X e U) ∧
        event X b U = event X s U-η*(event X d U-event X e U)) ∧
      ∀ ε : ℝ, 0 < ε →
        delta u s p p (switch s a b i j) ε = 2*ε*p i*p j*η^2*c ∧
        0 < delta u s p p (switch s a b i j) ε := by
  intro d e u c
  letI := X.prob _ s.property
  have nE : s.val Eᶜ ≠ 0 := fun h =>
    nd (le_antisymm ((measure_mono (Set.disjoint_left.mp dis : D ⊆ Eᶜ)).trans h.le) bot_le)
  have nD : s.val Dᶜ ≠ 0 := fun h =>
    ne' (le_antisymm ((measure_mono (Set.disjoint_left.mp dis.symm : E ⊆ Dᶜ)).trans h.le) bot_le)
  obtain ⟨a,ha⟩ := shiftLaw X s d E hE ne' nE η pos he
  obtain ⟨b,hb⟩ := shiftLaw X s e D hD nd nD η pos hd
  have hb' (f) (h : affineLaw X f) : f b = f s-η*(f d-f e) := by
    rw [hb _ h];change f s+η*(f e-f d) = _;ring
  have neq : a ≠ s := by
    have x : event X d D = 1 := by
      change (cond s.val D D).toReal = 1
      rw [cond_apply_self nd (measure_ne_top _ _),ENNReal.toReal_one]
    have y : event X e D = 0 := by
      change (cond s.val E D).toReal = 0
      rw [cond_apply hE,Set.disjoint_iff_inter_eq_empty.mp dis.symm]
      simp
    have z : event X a D = event X s D+η*(event X d D-event X e D) := ha _ (eventAffine X D)
    intro eq;rw [eq,x,y] at z;linarith
  have proof (ε : ℝ) := conditional p hp u s d e a b η pos neq best ess
    (fun t => ha _ (payAffine X v hv t).1) (fun t => hb' _ (payAffine X v hv t).1)
    (fun t => ha _ (payAffine X v hv t).2) (fun t => hb' _ (payAffine X v hv t).2) i j ne ε
  have hc : 0 < c := by dsimp [c];linarith [(proof 1).1]
  refine ⟨hc,a,b,fun U => ⟨ha _ (eventAffine X U),hb' _ (eventAffine X U)⟩,?_⟩
  intro ε hε
  have h : delta u s p p (switch s a b i j) ε = 2*ε*p i*p j*η^2*c := (proof ε).2
  exact ⟨h,by rw [h];positivity⟩
end
end Devices

/-! ## Smooth -/
namespace Devices
open Filter Asymptotics
open scoped Topology
noncomputable section

lemma taylor2 (f : ℝ → ℝ) (hf : ContDiffAt ℝ 2 f 0) :
    (fun t => f t - (f 0 + t*deriv f 0 + t^2/2*iteratedDeriv 2 f 0)) =o[𝓝 0]
      (fun t => t^2) := by
  obtain ⟨u,hu,h⟩ := hf.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r,hr,hru⟩ := Metric.mem_nhds_iff.mp hu
  have mem := Metric.ball_mem_nhds (0 : ℝ) hr
  have H := taylor_isLittleO (n := 2) (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr) (h.mono hru)
  rw [nhdsWithin_eq_nhds.mpr mem] at H
  simp only [sub_zero] at H
  apply H.congr_left
  intro t
  rw [show (2 : ℕ) = 1+1 from rfl,taylorWithinEval_succ,taylorWithinEval_succ]
  simp [taylor_within_zero_eval,iteratedDerivWithin_of_isOpen Metric.isOpen_ball (Metric.mem_ball_self hr),Nat.factorial]
  ring_nf
  simp

/-- f,g are own-payoff changes along the two unilateral paths; h,k are
the two changes against the partner's moving action. The directional
second derivatives are encoded by A,B and the two mixed terms C,D. -/
theorem smoothPaths (f g h k : ℝ → ℝ) (A B C D e : ℝ)
    (sf : ContDiffAt ℝ 2 f 0) (sg : ContDiffAt ℝ 2 g 0)
    (sh : ContDiffAt ℝ 2 h 0) (sk : ContDiffAt ℝ 2 k 0)
    (f0 : f 0 = 0) (g0 : g 0 = 0) (h0 : h 0 = 0) (k0 : k 0 = 0)
    (f1 : deriv f 0 = 0) (g1 : deriv g 0 = 0)
    (h1 : deriv h 0 = 0) (k1 : deriv k 0 = 0)
    (f2 : iteratedDeriv 2 f 0 = A) (g2 : iteratedDeriv 2 g 0 = B)
    (h2 : iteratedDeriv 2 h 0 = A+2*C) (k2 : iteratedDeriv 2 k 0 = B+2*D) :
    (fun t => (1-e)*(f t+g t)+e*(h t+k t)-t^2*((A+B)/2+e*(C+D))) =o[𝓝 0]
       (fun t => t^2) := by
  have a := ((taylor2 f sf).add (taylor2 g sg)).const_mul_left (1-e)
  have b := ((taylor2 h sh).add (taylor2 k sk)).const_mul_left e
  apply (a.add b).congr_left
  intro t
  rw [f0,g0,h0,k0,f1,g1,h1,k1,f2,g2,h2,k2]
  ring

theorem localThreshold (H G e : ℝ) (h : G ≠ 0) :
    (0 < H+2*e*G ∨ 0 < H-2*e*G) ↔ -H/(2*|G|) < e ∨ e < H/(2*|G|) := by
  have hg := abs_pos.mpr h
  rw [div_lt_iff₀ (by positivity), lt_div_iff₀ (by positivity)]
  rcases lt_or_gt_of_ne h with h|h
  · rw [abs_of_neg h]
    constructor <;> rintro (h'|h')
    · right; linarith
    · left; linarith
    · right; linarith
    · left; linarith
  · rw [abs_of_pos h]
    constructor <;> rintro (h'|h')
    · left; linarith
    · right; linarith
    · left; linarith
    · right; linarith

theorem thresholdShare (H G e : ℝ) (h : G ≠ 0) (hh : H < 0) (he : 0 ≤ e) :
    (0 < H+2*e*G ∨ 0 < H-2*e*G) ↔ -H/(2*|G|) < e := by
  rw [localThreshold H G e h,or_iff_left]
  exact not_lt_of_ge (le_trans (div_nonpos_of_nonpos_of_nonneg hh.le (by positivity)) he)
end
end Devices

/-! ## Calculus -/
namespace Devices
noncomputable section
open Filter Asymptotics
open scoped Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
def line (x v : E) (t : ℝ) := x + t • v
lemma lineD (x v : E) (t : ℝ) : HasDerivAt (line x v) v t := by
  simpa only [one_smul] using (((hasDerivAt_id' t).smul_const v).const_add x)

lemma lineJet (u : E → ℝ) (x v : E) (hu : ContDiffAt ℝ 2 u x) :
    ContDiffAt ℝ 2 (u ∘ line x v) 0 ∧
    deriv (u ∘ line x v) 0 = fderiv ℝ u x v ∧
    iteratedDeriv 2 (u ∘ line x v) 0 = fderiv ℝ (fderiv ℝ u) x v v := by
  have h0 : line x v 0 = x := by simp [line]
  have h : ContDiffAt ℝ 2 u (line x v 0) := by rwa [h0]
  have d (t : ℝ) (ht : ContDiffAt ℝ 2 u (line x v t)) :
      deriv (u ∘ line x v) t = fderiv ℝ u (line x v t) v :=
    ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (lineD x v t)).deriv
  refine ⟨h.comp 0 (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)),by rw [d _ h,h0],?_⟩
  have hh : deriv (u ∘ line x v) =ᶠ[𝓝 0] fun t => fderiv ℝ u (line x v t) v := by
    filter_upwards [(lineD x v 0).continuousAt.eventually (h.eventually (by simp))] with t ht
    exact d t ht
  have h2 := ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt le_rfl).hasFDerivAt
  have h3 := (h2.comp_hasDerivAt 0 (lineD x v 0)).clm_apply (hasDerivAt_const (0:ℝ) v)
  rw [show (2:ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,hh.deriv_eq]
  simpa [Function.comp_def,h0] using h3.deriv

def curvature (u : E × E → ℝ) (s a : E) :=
  fderiv ℝ (fderiv ℝ u) (s,s) (a,0) (a,0)
def interaction (u : E × E → ℝ) (s a b : E) :=
  fderiv ℝ (fderiv ℝ u) (s,s) (a,0) (0,b)

def pathGain (u : E × E → ℝ) (s a b : E) (t : ℝ) :=
  u (line s a t,line s b t)-u (s,line s b t)

theorem pathTaylor (u : E × E → ℝ) (s a b : E) (hu : ContDiffAt ℝ 2 u (s,s))
    (hs : IsLocalMax (fun x => u (x,s)) s) :
    (fun t => pathGain u s a b t - t^2*(curvature u s a/2+interaction u s a b))
       =o[𝓝 0] fun t => t^2 := by
  let x : E × E := (s,s)
  let v : E × E := (a,0)
  let w : E × E := (0,b)
  have d : fderiv ℝ u x v = 0 := by
    have h0 : line s a 0 = s := by simp [line]
    have h : IsLocalMax (u ∘ line x v) 0 := by
      have k : IsLocalMax (fun t => u (line s a t,s)) 0 := by
        change ∀ᶠ t in 𝓝 (0 : ℝ), u (line s a t,s) ≤ u (line s a 0,s)
        rw [h0]
        have hh : Tendsto (line s a) (𝓝 0) (𝓝 s) := by simpa only [h0] using (lineD s a 0).continuousAt.tendsto
        exact hh.eventually (show ∀ᶠ x in 𝓝 s, u (x,s) ≤ u (s,s) from hs)
      simpa [Function.comp_def,line,x,v] using k
    rw [← (lineJet u x v hu).2.1]
    exact h.hasDerivAt_eq_zero (((lineJet u x v hu).1.differentiableAt (by norm_num)).hasDerivAt)
  obtain ⟨h1,d1,e1⟩ := lineJet u x (v+w) hu
  obtain ⟨h2,d2,e2⟩ := lineJet u x w hu
  have sym := hu.isSymmSndFDerivAt (by simp) w v
  have first : fderiv ℝ u x (v+w) = fderiv ℝ u x w := by rw [map_add,d,zero_add]
  have second : fderiv ℝ (fderiv ℝ u) x (v+w) (v+w) =
      curvature u s a+2*interaction u s a b+fderiv ℝ (fderiv ℝ u) x w w := by
    change fderiv ℝ (fderiv ℝ u) x w v = _ at sym
    simp only [map_add,ContinuousLinearMap.add_apply,sym]
    change _ = fderiv ℝ (fderiv ℝ u) x v v+2*fderiv ℝ (fderiv ℝ u) x v w+_
    ring
  apply ((taylor2 _ h1).sub (taylor2 _ h2)).congr_left
  intro t
  dsimp only
  rw [d1,d2,e1,e2,first,second]
  have eq (r : ℝ) : line x (v+w) r = (line s a r,line s b r) := by simp [line,x,v,w]
  have eq' (r : ℝ) : line x w r = (s,line s b r) := by simp [line,x,w]
  simp only [Function.comp_apply,eq,eq',pathGain,show line s a 0 = s from by simp [line]]
  ring

theorem proposition3 {I : Type} [Fintype I] [DecidableEq I] (p : I → ℝ)
    (hp : ∑ i, p i = 1) (i j : I) (ne : i ≠ j)
    (u : E × E → ℝ) (s a b : E) (hu : ContDiffAt ℝ 2 u (s,s))
    (hs : IsLocalMax (fun x => u (x,s)) s) (e : ℝ) :
    (fun t => delta (fun x y => u (x,y)) s p p
      (switch s (line s a t) (line s b t) i j) e -
      p i*p j*t^2*((curvature u s a+curvature u s b)/2+
      e*(interaction u s a b+interaction u s b a))) =o[𝓝 0] fun t => t^2 := by
  have f := ((pathTaylor u s a 0 hu hs).add (pathTaylor u s b 0 hu hs)).const_mul_left (1-e)
  have g := ((pathTaylor u s a b hu hs).add (pathTaylor u s b a hu hs)).const_mul_left e
  apply ((f.add g).const_mul_left (p i*p j)).congr_left
  intro t
  dsimp only
  rw [pairDelta p hp _ _ _ _ i j ne]
  simp only [pathGain,gap,interaction,show line s 0 t = s from by simp [line],
    show ((0,0) : E × E) = 0 from rfl,map_zero]
  ring
end
end Devices

/-! ## Entry -/
namespace Devices
noncomputable section
open Finset
variable {I X : Type} [Fintype I]

theorem twoMass (P Q c : ℝ) (hp : 0 ≤ P) (hq : 0 ≤ Q) :
    (∃ x y : ℝ, 0 < x ∧ 0 < y ∧ x+y = 1 ∧ x*P+y*Q < x*y*c) ↔
    (Real.sqrt P+Real.sqrt Q)^2 < c := by
  have ha := Real.sqrt_nonneg P
  have hb := Real.sqrt_nonneg Q
  have aa := Real.sq_sqrt hp
  have bb := Real.sq_sqrt hq
  constructor
  · rintro ⟨x,y,hx,hy,hs,h⟩
    apply lt_of_mul_lt_mul_left _ (mul_pos hx hy).le
    have he : x*y*(√P+√Q)^2+(x*√P-y*√Q)^2 = (x+y)*(x*P+y*Q) := by
      linear_combination (x+y)*x*aa + (x+y)*y*bb
    rw [hs,one_mul] at he
    linarith [sq_nonneg (x*√P-y*√Q)]
  · intro h
    have hc : 0 < c := lt_of_le_of_lt (sq_nonneg _) h
    have hd : (√P-√Q)^2 < c := by nlinarith [mul_nonneg ha hb]
    let x := (c+Q-P)/(2*c)
    let y := (c+P-Q)/(2*c)
    refine ⟨x,y,div_pos (by nlinarith [mul_nonneg ha hb]) (by positivity),
      div_pos (by nlinarith [mul_nonneg ha hb]) (by positivity),?_,?_⟩
    · dsimp [x,y]; field_simp; ring
    have eq : (x*y*c-(x*P+y*Q))*(4*c) = (c-(√P+√Q)^2)*(c-(√P-√Q)^2) := by
      dsimp [x,y]
      field_simp
      rw [← aa,← bb,Real.sqrt_sq ha,Real.sqrt_sq hb]
      ring
    have hpos := mul_pos (sub_pos.mpr h) (sub_pos.mpr hd)
    rw [← eq] at hpos
    exact sub_pos.mp (pos_of_mul_pos_left hpos (by positivity))

def score (u : X → X → ℝ) (s : X) (P Q x y : ℝ) (a b : X) :=
  x*y*(u a b+u b a-2*u s s)-x*P*(u s a-u s s)-y*Q*(u s b-u s s)

theorem scoreSum (p q : I → ℝ) (hp : prob p) (hq : prob q) (u : X → X → ℝ)
    (s : X) (x : I → I → X) :
    (∑ i, ∑ j, score u s (p j) (p i) (q i) (q j) (x i j) (x j i)) =
    2*(avg q q (fun i j => u (x i j) (x j i))-avg q p (fun i j => u s (x i j))) := by
  let f := fun i j => q i*q j*(u (x i j) (x j i)-u s s)-q i*p j*(u s (x i j)-u s s)
  have hf : (∑ i, ∑ j, f i j) = avg q q (fun i j => u (x i j) (x j i))-avg q p (fun i j => u s (x i j)) := by
    have h := sub q q (fun i j => u (x i j) (x j i)) (fun _ _ => u s s)
    have g := sub p q (fun i j => u s (x i j)) (fun _ _ => u s s)
    rw [norm q q hq.2 hq.2] at h
    rw [norm p q hp.2 hq.2] at g
    simp only [f,sum_sub_distrib]
    unfold avg at *
    linarith
  have flip : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  have hcell (i j : I) : score u s (p j) (p i) (q i) (q j) (x i j) (x j i) = f i j + f j i := by
    dsimp [score,f]; ring
  simp only [hcell,sum_add_distrib,flip,hf]
  ring
end
end Devices

/-! ## Unrestricted -/
namespace Devices
noncomputable section
open Finset
variable {I X : Type} [Fintype I] (p q : I → ℝ) (u : X → X → ℝ) (s : X)

def feasible (i : I) (a : X) := p i = 0 ∨ u a s = u s s
def pairEntry := ∃ (i j : I) (a b : X), feasible p u s j a ∧ feasible p u s i b ∧
    (i = j → a = b) ∧ 0 < score u s (p j) (p i) (q i) (q j) a b

theorem pairEntry_iff (hp : prob p) (hq : prob q) (hs : ∀ a, u a s ≤ u s s) :
    (∃ x, Invades (delta u s p q x)) ↔ pairEntry p q u s := by
  classical
  have crit (x : I → I → X) : Invades (delta u s p q x) ↔
      K u s p q x = 0 ∧ 0 < ∑ i, ∑ j, score u s (p j) (p i) (q i) (q j) (x i j) (x j i) := by
    have hk : 0 ≤ K u s p q x := sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hq.1 i) (hp.1 j)) (sub_nonneg.mpr (hs _))
    have h := sub p q (fun _ _ => u s s) (fun i j => u (x i j) s)
    rw [norm p q hp.2 hq.2] at h
    have he : delta u s p q x = fun e =>
      e*(avg q q (fun i j => u (x i j) (x j i))-avg q p (fun i j => u s (x i j)))-(1-e)*K u s p q x := by
      funext e; unfold delta K; rw [h]; ring
    rw [he,rare _ _ hk,scoreSum p q hp hq u s x,mul_pos_iff_of_pos_left (by norm_num : (0:ℝ)<2)]
  constructor
  · rintro ⟨x,hx⟩
    obtain ⟨hk,ht⟩ := (crit x).mp hx
    have avail (i j : I) (hi : q i ≠ 0) : feasible p u s j (x i j) := by
      have nn (r t : I) := mul_nonneg (mul_nonneg (hq.1 r) (hp.1 t))
          (sub_nonneg.mpr (hs (x r t)))
      unfold K avg at hk
      have row := (sum_eq_zero_iff_of_nonneg (fun m _ => sum_nonneg (fun n _ => nn m n))).mp hk i (mem_univ _)
      have cell := (sum_eq_zero_iff_of_nonneg (fun n _ => nn i n)).mp row j (mem_univ _)
      rcases mul_eq_zero.mp cell with h|h
      · exact Or.inl ((mul_eq_zero.mp h).resolve_left hi)
      · exact Or.inr (sub_eq_zero.mp h).symm
    let y := fun i j => if q i=0 then s else x i j
    have ha (i j : I) : feasible p u s j (y i j) := by
      dsimp [y]; split
      · exact Or.inr rfl
      · exact avail i j (by assumption)
    by_contra hn
    apply (not_le.mpr ht)
    apply sum_nonpos; intro i _
    apply sum_nonpos; intro j _
    have he : score u s (p j) (p i) (q i) (q j) (x i j) (x j i) =
        score u s (p j) (p i) (q i) (q j) (y i j) (y j i) := by
      dsimp [y,score]; split_ifs <;> simp_all
    rw [he]
    exact le_of_not_gt fun h => hn ⟨i,j,_,_,ha i j,ha j i,by rintro rfl; rfl,h⟩
  · rintro ⟨i,j,a,b,ha,hb,hab,gt⟩
    let x := switch s a b i j
    refine ⟨x,(crit x).mpr ⟨?_,?_⟩⟩
    · apply sum_eq_zero; intro r _
      apply sum_eq_zero; intro t _
      dsimp [x,switch]
      split
      · next h => obtain ⟨rfl,rfl⟩ := h; rcases ha with h|h <;> simp [h]
      split
      · next h => obtain ⟨rfl,rfl⟩ := h; rcases hb with h|h <;> simp [h]
      simp
    · let f := fun r t => score u s (p t) (p r) (q r) (q t) (x r t) (x t r)
      have h1 : x i j = a := by simp [x,switch]
      have h2 : x j i = b := by
        by_cases h : i=j
        · subst j; simp [x,switch,hab rfl]
        simp [x,switch,Ne.symm h]
      have hij : 0 < f i j := by simpa only [f,h1,h2] using gt
      have hji : 0 < f j i := by
        dsimp [f]; rw [h1,h2]; unfold score at *; linarith
      have nn (r t : I) : 0 ≤ f r t := by
        by_cases h : r=i ∧ t=j
        · rw [h.1,h.2]; exact hij.le
        by_cases k : r=j ∧ t=i
        · rw [k.1,k.2]; exact hji.le
        have h' : ¬(t=j ∧ r=i) := fun z => h z.symm
        have k' : ¬(t=i ∧ r=j) := fun z => k z.symm
        simp [f,score,x,switch,h,k,h',k']
        apply le_of_eq; ring
      exact sum_pos' (fun r _ => sum_nonneg (fun t _ => nn r t))
        ⟨i,mem_univ _,sum_pos' (fun t _ => nn i t) ⟨j,mem_univ _,hij⟩⟩
end
end Devices

/-! ## Alphabet -/
namespace Devices
open Finset
noncomputable section
variable {I X : Type} [Fintype I] (p : I → ℝ) (u : X → X → ℝ) (s : X)

def testA (D : I → X → Prop) :=
  (∃ j a, D j a ∧ p j * (u s a-u s s) < 0) ∨
  (∃ i t, feasible p u s i t ∧ p i*(u s t-u s s) < u t t-u s s) ∨
  (∃ i j a b, i ≠ j ∧ D j a ∧ D i b ∧
    0 ≤ p j*(u s a-u s s) ∧ 0 ≤ p i*(u s b-u s s) ∧
    (√(p j*(u s a-u s s))+√(p i*(u s b-u s s)))^2 < u a b+u b a-2*u s s)

def twoLabels (q : I → ℝ) := ∃ i j, ∀ k, k ≠ i → k ≠ j → q k = 0

lemma normMass (P Q x y c : ℝ) (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (mass : x+y ≤ 1)
    (h : x*P+y*Q < x*y*c) :
    (√P+√Q)^2 < c := by
  have h0 := add_nonneg (mul_nonneg hx hp) (mul_nonneg hy hq)
  have xp : 0 < x := by
    rcases hx.eq_or_lt with t|t
    · rw [← t] at h h0; linarith
    exact t
  have yp : 0 < y := by
    rcases hy.eq_or_lt with t|t
    · rw [← t] at h h0; linarith
    exact t
  have d := add_pos xp yp
  exact (twoMass P Q c hp hq).mp (by
    refine ⟨x/(x+y),y/(x+y),div_pos xp d,div_pos yp d,?_,?_⟩
    · field_simp
    · have b := mul_le_of_le_one_left h0 mass
      field_simp
      linarith)

-- D is the pure-action subset. The two reduction hypotheses are separately
-- stated so the result also applies to payoff sets with other extreme points.
theorem entryTest (hp : prob p) (hs : ∀ a, u a s ≤ u s s) (many : ∀ i : I, ∃ j, j ≠ i)
    (D : I → X → Prop) (valid : ∀ i a, D i a → feasible p u s i a)
    (minimize : ∀ i a, feasible p u s i a → ∃ b, D i b ∧ u s b ≤ u s a)
    (maximize : ∀ i j a b x y, feasible p u s j a → feasible p u s i b →
      0 < score u s (p j) (p i) x y a b →
      ∃ a' b', D j a' ∧ D i b' ∧ 0 < score u s (p j) (p i) x y a' b') :
    ((∃ q, prob q ∧ ∃ x, Invades (delta u s p q x)) ↔ testA p u s D) ∧
    (testA p u s D → ∃ q, prob q ∧ twoLabels q ∧ ∃ x, Invades (delta u s p q x)) := by
  classical
  have back : testA p u s D → ∃ q, prob q ∧ twoLabels q ∧ ∃ x, Invades (delta u s p q x) := by
    have prob1 (i : I) : prob (pure i) := by
      constructor
      · intro k; simp [pure]; split <;> norm_num
      · simp [pure]
    have two (i : I) : twoLabels (pure i) := ⟨i,i,fun k h _ => by simp [pure,h]⟩
    rintro (⟨j,a,ha,h⟩|⟨i,t,ht,h⟩|⟨i,j,a,b,ne,ha,hb,pa,pb,h⟩)
    · obtain ⟨i,ne⟩ := many j
      refine ⟨_,prob1 i,two i,(pairEntry_iff p _ u s hp (prob1 i) hs).mpr
        ⟨i,j,a,s,valid j a ha,Or.inr rfl,fun e => (ne e).elim,?_⟩⟩
      simp [score,pure,Ne.symm ne]; linarith
    · refine ⟨_,prob1 i,two i,(pairEntry_iff p _ u s hp (prob1 i) hs).mpr
        ⟨i,i,t,t,ht,ht,fun _ => rfl,?_⟩⟩
      simp [score,pure]; linarith
    · obtain ⟨x,y,hx,hy,hxy,hgt⟩ := (twoMass _ _ _ pa pb).mpr h
      let q := fun k => pure i k*x + pure j k*y
      have hq : prob q := by
        constructor
        · intro k; exact add_nonneg (mul_nonneg ((prob1 i).1 _) hx.le) (mul_nonneg ((prob1 j).1 _) hy.le)
        · simp [q,pure,ite_mul,sum_add_distrib,hxy]
      refine ⟨q,hq,⟨i,j,fun k a b => by simp [q,pure,a,b]⟩,(pairEntry_iff p _ u s hp hq hs).mpr
        ⟨i,j,a,b,valid j a ha,valid i b hb,fun e => (ne e).elim,?_⟩⟩
      simp [score,q,pure,ne,Ne.symm ne]; linarith
  refine ⟨⟨?_,fun h => by obtain ⟨q,hq,_,a⟩ := back h; exact ⟨q,hq,a⟩⟩,back⟩
  rintro ⟨q,hq,hx⟩
  obtain ⟨i,j,a,b,ha,hb,he,gt⟩ := (pairEntry_iff p _ u s hp hq hs).mp hx
  by_cases neg : ∃ j a, D j a ∧ p j * (u s a-u s s) < 0
  · exact Or.inl neg
  have nonneg (j : I) (a : X) (ha : D j a) : 0 ≤ p j * (u s a-u s s) :=
    le_of_not_gt fun h => neg ⟨j,a,ha,h⟩
  right
  by_cases ne : i = j
  · have ab := he ne
    subst j b
    obtain ⟨c,hc,hca⟩ := minimize i a ha
    have h := (nonneg i c hc).trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hca _) (hp.1 i))
    have hi := hq.1 i
    have bound := le_trans (single_le_sum (f := q) (fun a _ => hq.1 a) (mem_univ i)) hq.2.le
    refine Or.inl ⟨i,a,ha,?_⟩
    by_contra! hbad
    unfold score at gt
    have h1 := mul_le_mul_of_nonneg_left hbad (sq_nonneg (q i))
    have h2 := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hi bound) h
    linarith
  obtain ⟨a',b',da,db,pos⟩ := maximize i j a b _ _ ha hb gt
  have mass : q i+q j ≤ 1 := by
    have h := sum_le_sum_of_subset_of_nonneg (f := q) (subset_univ ({i,j} : Finset I)) (fun k _ _ => hq.1 k)
    simpa [ne,hq.2] using h
  refine Or.inr ⟨i,j,a',b',ne,da,db,nonneg j a' da,nonneg i b' db,?_⟩
  apply normMass _ _ _ _ _ (nonneg j a' da) (nonneg i b' db) (hq.1 i) (hq.1 j) mass
  unfold score at pos
  linarith
end
end Devices

/-! ## Finite -/
namespace Devices
noncomputable section
open Finset
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

abbrev Law (J : Type) [Fintype J] := {x : J → ℝ // prob x}
def unitLaw (j : J) : Law J := ⟨pure j,by
  constructor
  · intro k; dsimp [pure]; split <;> norm_num
  · simp [pure]⟩
def game (A : J → J → ℝ) (a b : Law J) := mix A a.val b.val

lemma leftGame (A : J → J → ℝ) (a b : Law J) :
    ∑ j, a.val j*game A (unitLaw j) b = game A a b := by
  simp [unitLaw,game,mix,avg,pure,ite_mul,mul_sum,mul_assoc]
lemma rightGame (A : J → J → ℝ) (a b : Law J) :
    ∑ j, a.val j*game A b (unitLaw j) = game A b a := by
  simp [unitLaw,game,mix,avg,pure,mul_ite,ite_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

lemma select (a : Law J) (f : Law J → ℝ)
    (aff : ∑ j, a.val j*f (unitLaw j) = f a) :
    ∃ j, 0 < a.val j ∧ f a ≤ f (unitLaw j) := by
  by_contra hn
  have h (j : J) (p : 0 < a.val j) : a.val j*f (unitLaw j) < a.val j*f a :=
    mul_lt_mul_of_pos_left (lt_of_not_ge (fun h => hn ⟨j,p,h⟩)) p
  have g (j : J) : a.val j*f (unitLaw j) ≤ a.val j*f a := by
    rcases (a.property.1 j).eq_or_lt with e|p
    · simp [← e]
    exact (h j p).le
  obtain ⟨j,hj,p⟩ := (sum_pos_iff_of_nonneg (fun i _ => a.property.1 i)).mp
    (show 0 < ∑ i, a.val i by rw [a.property.2]; norm_num)
  have hlt := sum_lt_sum (fun i _ => g i) ⟨j,hj,h j p⟩
  rw [aff,← sum_mul,a.property.2,one_mul] at hlt
  exact (lt_irrefl _ hlt)

variable (p : I → ℝ) (A : J → J → ℝ) (s : Law J)
def Dpure (i : I) (a : Law J) := feasible p (game A) s i a ∧ ∃ j, a = unitLaw j

omit [Fintype I] in
lemma pureFeasible (hs : ∀ a, game A a s ≤ game A s s)
    (i : I) (a : Law J) (ha : feasible p (game A) s i a) (j : J) (hj : 0 < a.val j) :
    Dpure p A s i (unitLaw j) := by
  refine ⟨?_,j,rfl⟩
  rcases ha with h|h
  · exact Or.inl h
  right
  by_contra he
  have hlt := sum_lt_sum (s := univ) (fun k _ =>
    mul_le_mul_of_nonneg_left (hs (unitLaw k)) (a.property.1 k))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hs _) he) hj⟩
  rw [leftGame,← sum_mul,a.property.2,one_mul,h] at hlt
  exact (lt_irrefl _ hlt)

omit [Fintype I] in
lemma improve (hs : ∀ a, game A a s ≤ game A s s)
    (j : I) (a b : Law J) (P Q x y : ℝ) (ha : feasible p (game A) s j a) :
    ∃ a', Dpure p A s j a' ∧
      score (game A) s P Q x y a b ≤ score (game A) s P Q x y a' b := by
  let f := fun z => score (game A) s P Q x y z b
  have aff : ∑ k, a.val k*f (unitLaw k) = f a := by
    have eq (z : Law J) : f z = x*y*game A z b + x*y*game A b z -
        x*P*game A s z + (-2*x*y*game A s s+x*P*game A s s-y*Q*(game A s b-game A s s)) := by
      dsimp [f,score];ring
    have swap (r c v : ℝ) : r*(c*v)=c*(r*v) := by ring
    simp only [eq,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    simp_rw [swap (a.val _) (x*y),swap (a.val _) (x*P)]
    simp only [← mul_sum,leftGame,rightGame,← sum_mul,a.property.2,one_mul]
  obtain ⟨k,hk,g⟩ := select a f aff
  exact ⟨_,pureFeasible p A s hs j a ha k hk,g⟩

theorem theoremA (hp : prob p) (hs : ∀ a, game A a s ≤ game A s s)
    (many : ∀ i : I, ∃ j, j ≠ i) :
    ((∃ q, prob q ∧ ∃ x, Invades (delta (game A) s p q x)) ↔ testA p (game A) s (Dpure p A s)) ∧
    (testA p (game A) s (Dpure p A s) →
       ∃ q, prob q ∧ twoLabels q ∧ ∃ x, Invades (delta (game A) s p q x)) := by
  apply entryTest p (game A) s hp hs many _ (fun _ _ h => h.1)
  · intro i a ha
    have eq : ∑ k, a.val k*(-game A s (unitLaw k)) = -game A s a := by
      simp only [mul_neg,sum_neg_distrib,rightGame]
    obtain ⟨k,hk,g⟩ := select a (fun z => -game A s z) eq
    exact ⟨_,pureFeasible p A s hs i a ha k hk,neg_le_neg_iff.mp g⟩
  · intro i j a b x y ha hb h
    obtain ⟨a',da,gt⟩ := improve p A s hs j a b (p j) (p i) x y ha
    obtain ⟨b',db,gt'⟩ := improve p A s hs i b a' (p i) (p j) y x hb
    refine ⟨a',b',da,db,?_⟩
    unfold score at *
    linarith
end
end Devices

/-! ## Stability -/
namespace Devices
noncomputable section
open Finset
variable {I : Type} [Fintype I]

/-- Equation (2) in a summation form. The diagonal terms are the
tie-payoff differences after subtracting the linear tie contribution. -/
lemma cancellation (p q T : I → ℝ) (B : I → I → ℝ) (v : ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (eq : ∀ i, ∑ j, p j*B i j = v) :
    (∑ i, (T i + ∑ j, (q i-p i)*q j*B i j)) =
    ∑ i, (T i + ∑ j, (q i-p i)*(q j-p j)*B i j) := by
  have h : (∑ i, ∑ j, (q i-p i)*p j*B i j) = 0 := by
    simp only [mul_assoc,← mul_sum,eq,← sum_mul,sum_sub_distrib,hp,hq,sub_self,zero_mul]
  simp only [mul_sub,sub_mul,sum_sub_distrib,sum_add_distrib] at h ⊢
  linarith

lemma meanRole (d : I → ℝ) (B : I → I → ℝ) (r : ℝ)
    (hd : ∑ i, d i = 0) (diag : ∀ i, B i i = 0)
    (pair : ∀ i j, i ≠ j → B i j + B j i = 2*r) :
    (∑ i, ∑ j, d i*d j*B i j) = -r*∑ i, d i^2 := by
  classical
  let f := fun i j => d i*d j*B i j
  have h (i j : I) : f i j + f j i = 2*r*d i*d j -
      (if j=i then 2*r*d i^2 else 0) := by
    by_cases he : j=i
    · subst j; simp [f,diag]; ring
    · rw [if_neg he]
      dsimp [f]
      linear_combination d i*d j*pair i j (Ne.symm he)
  have h1 : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  have h2 : (∑ i, ∑ j, (f i j + f j i)) = - (2*r*∑ i, d i^2) := by
    simp [h,sum_sub_distrib,← mul_sum,hd]
  simp only [sum_add_distrib,h1] at h2
  dsimp [f] at h2
  linarith

/-- A direction is represented by its mass change and its tie quadratic value.
D contains all feasible directions, including those feasible after scaling. -/
def PD (D : ℝ → ℝ → Prop) (r : ℝ) := ∀ m a, D m a → a < r*m^2

theorem necessity (D E : ℝ → ℝ → Prop) (r : ℝ)
    (scaleD : ∀ m a t, D m a → t ≠ (0:ℝ) → D (t*m) (t^2*a))
    (scaleE : ∀ m a t, E m a → t ≠ (0:ℝ) → E (t*m) (t^2*a))
    (zd : ∀ a, D 0 a → a < 0) (ze : ∀ a, E 0 a → a < 0)
    (stable : ∀ a b, D 1 a → E (-1) b → a+b-2*r < 0) :
    PD D r ∨ PD E r := by
  by_contra hh
  have hd : ¬ PD D r := fun h => hh (Or.inl h)
  have he : ¬ PD E r := fun h => hh (Or.inr h)
  unfold PD at hd he
  push_neg at hd he
  obtain ⟨m,a,da,ha⟩ := hd
  obtain ⟨n,b,eb,hb⟩ := he
  have hm : m ≠ 0 := by intro h; subst m; linarith [zd _ da]
  have hn : n ≠ 0 := by intro h; subst n; linarith [ze _ eb]
  have d := scaleD m a m⁻¹ da (inv_ne_zero hm)
  have e := scaleE n b (-n⁻¹) eb (neg_ne_zero.mpr (inv_ne_zero hn))
  rw [inv_mul_cancel₀ hm] at d
  rw [neg_mul,inv_mul_cancel₀ hn] at e
  have hda : r ≤ m⁻¹^2*a := by
    rw [inv_pow,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_ne_zero hm)]
    exact ha
  have heb : r ≤ (-n⁻¹)^2*b := by
    rw [neg_sq,inv_pow,inv_mul_eq_div,le_div_iff₀ (sq_pos_of_ne_zero hn)]
    exact hb
  linarith [stable _ _ d e]

theorem sufficiency (d a : I → ℝ) (r : ℝ)
    (bounds : ∀ i, a i ≤ r*(d i)^2)
    (strict : ∃ i, a i < r*(d i)^2) :
    (∑ i, a i) - r*(∑ i, d i^2) < 0 := by
  rw [mul_sum,sub_neg]
  obtain ⟨i,hi⟩ := strict
  exact sum_lt_sum (fun i _ => bounds i) ⟨i,mem_univ _,hi⟩


-- Positive and negative parts of a frequency perturbation, oriented so
-- that x is on the more profitable side. This formulation permits k = 2.
def splitShift (x y : I → ℝ) :=
  (∀ i, 0 ≤ x i) ∧ (∀ i, 0 ≤ y i) ∧ (∀ i, x i*y i = 0) ∧
  ∑ i, x i = ∑ i, y i ∧ 0 < ∑ i, x i

def squares (x : I → ℝ) := ∑ i, x i^2

lemma spread (x y : I → ℝ) (h : splitShift x y) :
    squares x ≤ ((Fintype.card I : ℝ)-1)*squares y := by
  classical
  obtain ⟨nn,np,dis,eq,pos⟩ := h
  obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun j _ => nn j)).mp pos
  have yi := (mul_eq_zero.mp (dis i)).resolve_left hi.ne'
  let w := fun j : I => if j=i then (0:ℝ) else 1
  have hw : ∑ j, (w j)^2 = (Fintype.card I : ℝ)-1 := by
    have h' (j : I) : (w j)^2 = 1-(if j=i then (1:ℝ) else 0) := by
      dsimp [w]; split <;> simp
    simp [h',sum_sub_distrib]
  have prod (j : I) : w j*y j = y j := by
    dsimp [w]; split <;> subst_vars <;> simp_all
  have c := sum_mul_sq_le_sq_mul_sq univ w y
  simp only [prod,hw] at c
  exact (sum_sq_le_sq_sum_of_nonneg (fun j _ => nn j)).trans (by rw [eq]; exact c)

theorem repertoire (G g R : ℝ) (hG : g ≤ G) (sz : 2 ≤ Fintype.card I) :
    (∀ x y : I → ℝ, splitShift x y →
        G*squares x+g*squares y < R*(squares x+squares y)) ↔
    ((Fintype.card I : ℝ)-1)*G+g < (Fintype.card I : ℝ)*R := by
  classical
  let k : ℝ := Fintype.card I
  have hk : 2 ≤ k := by unfold k; exact_mod_cast sz
  constructor
  · intro h
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card I)
    let x := fun j => if j=i then k-1 else 0
    let y := fun j => if j=i then (0:ℝ) else 1
    have sy (j : I) : y j = 1-(if j=i then (1:ℝ) else 0) := by
      dsimp [y]; split <;> simp
    have hy : ∑ j, y j = k-1 := by simp [sy,sum_sub_distrib,k]
    have hx : ∑ j, x j = k-1 := by simp [x]
    have dx : squares x = (k-1)^2 := by
      unfold squares
      have hx' (j : I) : x j ^ 2 = if j=i then (k-1)^2 else 0 := by
        dsimp [x]; split <;> simp
      simp [hx']
    have dy : squares y = k-1 := by
      have hy' (j : I) : y j ^ 2 = y j := by dsimp [y]; split <;> simp
      simp only [squares,hy',hy]
    have split : splitShift x y := by
      refine ⟨fun j => ?_,fun j => ?_,fun j => ?_,by rw [hx,hy],by rw [hx];linarith⟩
      · dsimp [x]; split <;> linarith
      · dsimp [y]; split <;> linarith
      · dsimp [x,y]; split <;> simp
    have a := h x y split
    rw [dx,dy] at a
    change (k-1)*G+g < k*R
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ k-1)
    linarith
  · intro h x y hs
    change (k-1)*G+g < k*R at h
    have he : squares x ≤ (k-1)*squares y := spread x y hs
    have hx : 0 < squares x := by
      obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun j _ => hs.1 j)).mp hs.2.2.2.2
      exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ i,pow_pos hi 2⟩
    have hy : 0 ≤ squares y := sum_nonneg fun j _ => sq_nonneg _
    have hm := mul_lt_mul_of_pos_right h (add_pos_of_pos_of_nonneg hx hy)
    have hn := mul_nonneg (sub_nonneg.mpr hG) (sub_nonneg.mpr he)
    apply lt_of_mul_lt_mul_left _ (by linarith : 0 ≤ k)
    linarith
end
end Devices

/-! ## Cone -/
namespace Devices
open Finset
noncomputable section
variable {I : Type} [Fintype I] {Z : Type}

/-- The cone is encoded by its image (linear term, quadratic term).
The origin is excluded from the strict negativity assumption. -/
structure Cone (Z : Type) where
  zero : Z
  l : Z → ℝ
  q : Z → ℝ
  lzero : l zero = 0
  qzero : q zero = 0
  neg : ∀ z, z ≠ zero → q z < 0
  scale : ℝ → Z → Z
  lin : ∀ a z, 0 ≤ a → l (scale a z) = a*l z
  quad : ∀ a z, 0 ≤ a → q (scale a z) = a^2*q z

variable (C : Cone Z)
def peak (r g : ℝ) :=
  (∀ z, r*C.l z+C.q z ≤ g) ∧ ∃ z, r*C.l z+C.q z = g

lemma sharp (r g : ℝ) (hp : peak C r g) (d : ℝ) (hd : 0 ≤ d) :
    (∀ z, d*r*C.l z+C.q z ≤ g*d^2) ∧ ∃ z, d*r*C.l z+C.q z = g*d^2 := by
  constructor
  · intro z
    rcases hd.eq_or_lt with h|h
    · rw [← h]; by_cases hz : z = C.zero
      · simp [hz,C.qzero]
      simp [(C.neg z hz).le]
    have h1 := hp.1 (C.scale d⁻¹ z)
    rw [C.lin _ _ (by positivity),C.quad _ _ (by positivity)] at h1
    field_simp at h1
    linarith
  · obtain ⟨z,hz⟩ := hp.2
    refine ⟨C.scale d z,?_⟩
    rw [C.lin _ _ hd,C.quad _ _ hd,← hz];ring

def scoreZ (d : I → ℝ) (z : I → Z) :=
  ∑ i, (d i*C.l (z i)+C.q (z i))

/-- Every direction of nonzero total redistribution admits a best choice
of tie adjustment. r indicates which direction attains the larger peak. -/
lemma attainable (G g r : ℝ) (hG : peak C r G) (hg : peak C (-r) g)
   (x y : I → ℝ) (h : splitShift x y) :
   let d := fun i => r*(x i-y i)
   (∀ z, scoreZ C d z ≤ G*squares x+g*squares y) ∧
   ∃ z, scoreZ C d z = G*squares x+g*squares y := by
  intro d
  have each (i : I) :
      (∀ z, d i*C.l z+C.q z ≤ G*x i^2+g*y i^2) ∧
      ∃ z, d i*C.l z+C.q z = G*x i^2+g*y i^2 := by
    rcases mul_eq_zero.mp (h.2.2.1 i) with a|b
    · have hd : d i = y i*(-r) := by dsimp [d];rw [a];ring
      rw [hd,a];simpa using sharp C _ _ hg _ (h.2.1 i)
    · have hd : d i = x i*r := by dsimp [d];rw [b];ring
      rw [hd,b];simpa using sharp C _ _ hG _ (h.1 i)
  unfold squares
  rw [mul_sum,mul_sum,← sum_add_distrib]
  constructor
  · exact fun z => sum_le_sum fun i _ => (each i).1 _
  · choose z hz using fun i => (each i).2
    exact ⟨z,sum_congr rfl fun i _ => hz i⟩

def directionStable (R : ℝ) (I : Type) [Fintype I] :=
  ∀ (d : I → ℝ) (z : I → Z), ∑ i, d i = 0 →
    (∃ i, d i ≠ 0 ∨ z i ≠ C.zero) → scoreZ C d z < R*squares d

lemma splitSq (x y : I → ℝ) (h : splitShift x y) (r : ℝ) (hr : r^2 = 1) :
    squares (fun i => r*(x i-y i)) = squares x+squares y := by
  unfold squares
  rw [← sum_add_distrib]
  apply sum_congr rfl;intro i _
  dsimp only
  rw [mul_pow,hr]
  linarith [h.2.2.1 i]

theorem coneThreshold (G g R r : ℝ) (hr : r^2 = 1) (hG : peak C r G)
    (hg : peak C (-r) g) (hle : g ≤ G) (sz : 2 ≤ Fintype.card I) :
    directionStable C R I ↔ ((Fintype.card I : ℝ)-1)*G+g < Fintype.card I*R := by
  rw [← repertoire G g R hle sz]
  constructor
  · intro st x y h
    obtain ⟨z,hz⟩ := (attainable C G g r hG hg x y h).2
    have nz : ∃ i, r*(x i-y i) ≠ 0 ∨ z i ≠ C.zero := by
      obtain ⟨i,_,hi⟩ := (sum_pos_iff_of_nonneg (fun j _ => h.1 j)).mp h.2.2.2.2
      have yi := (mul_eq_zero.mp (h.2.2.1 i)).resolve_left hi.ne'
      exact ⟨i,Or.inl (mul_ne_zero (by intro he;rw [he] at hr;norm_num at hr)
        (by rw [yi,sub_zero];exact hi.ne'))⟩
    have t := st _ z (by simp [← mul_sum,sum_sub_distrib,h.2.2.2.1]) nz
    rw [hz,splitSq x y h r hr] at t
    exact t
  · intro st d z hd nz
    by_cases h : ∀ i, d i = 0
    · have hn : ∀ i, C.q (z i) ≤ 0 := by
        intro i;by_cases a : z i = C.zero
        · simp [a,C.qzero]
        exact (C.neg _ a).le
      obtain ⟨i,hz⟩ := nz
      have hi := hz.resolve_left (not_not.mpr (h i))
      simp [scoreZ,squares,h]
      exact sum_neg' (fun j _ => hn j) ⟨i,mem_univ _,C.neg _ hi⟩
    let x := fun i => max (r*d i) 0
    let y := fun i => max (-(r*d i)) 0
    have ex (i : I) : x i-y i = r*d i ∧ x i*y i = 0 := by
      dsimp [x,y]; rcases le_total 0 (r*d i) with t|t
      · rw [max_eq_left t,max_eq_right (neg_nonpos.mpr t)];simp
      · rw [max_eq_right t,max_eq_left (neg_nonneg.mpr t)];simp
    have eq : d = fun i => r*(x i-y i) := by
      funext i;rw [(ex i).1,← mul_assoc,← sq,hr,one_mul]
    have both : ∑ i, x i = ∑ i, y i := by
      rw [← sub_eq_zero,← sum_sub_distrib]
      simp only [fun i => (ex i).1,← mul_sum,hd,mul_zero]
    have pos : 0 < ∑ i, x i := by
      have nx (i : I) : 0 ≤ x i := le_max_right _ _
      have ny (i : I) : 0 ≤ y i := le_max_right _ _
      apply lt_of_le_of_ne (sum_nonneg (fun i _ => nx i))
      intro he
      have ax := (sum_eq_zero_iff_of_nonneg (fun i _ => nx i)).mp he.symm
      have ay := (sum_eq_zero_iff_of_nonneg (fun i _ => ny i)).mp (both.symm.trans he.symm)
      exact h fun i => by rw [eq];simp [ax i (mem_univ _),ay i (mem_univ _)]
    have spl : splitShift x y :=
      ⟨fun _ => le_max_right _ _,fun _ => le_max_right _ _,fun i => (ex i).2,both,pos⟩
    rw [eq,splitSq x y spl r hr]
    exact lt_of_le_of_lt ((attainable C G g r hG hg x y spl).1 z) (st x y spl)

-- Feasible tie adjustments are the perspective q_i (t_i-s).
-- 'radial' states that a feasible adjustment remains feasible after
-- mixing its best reply with the incumbent best reply.
def feasibleStable (p : I → ℝ) (R : ℝ) (ok : ℝ → Z → Prop) :=
  ∀ (d : I → ℝ) (z : I → Z), ∑ i, d i = 0 →
    (∀ i, 0 ≤ p i+d i ∧ ok (p i+d i) (z i)) →
    (∃ i, d i ≠ 0 ∨ z i ≠ C.zero) → scoreZ C d z < R*squares d

lemma shrink {P : I → ℝ → Prop}
    (h : ∀ i, ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b → P i a) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, P i a := by
  classical
  have aux (S : Finset I) : ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b → ∀ i ∈ S, P i a := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨b,hb,g⟩ := ih
      obtain ⟨c,hc,k⟩ := h i
      refine ⟨min b c,lt_min hb hc,fun a ha hle j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | h'
      · exact k a ha (le_trans hle (min_le_right _ _))
      exact g a ha (le_trans hle (min_le_left _ _)) j h'
  obtain ⟨b,hb,g⟩ := aux univ
  exact ⟨b,hb,fun i => g b hb le_rfl i (mem_univ _)⟩

theorem fullSupport (p : I → ℝ) (hp : ∀ i, 0 < p i) (R : ℝ) (ok : ℝ → Z → Prop)
    (radial : ∀ z, ∃ b : ℝ, 0 ≤ b ∧ ∀ a q : ℝ, 0 < a → a*b ≤ q → ok q (C.scale a z)) :
    feasibleStable C p R ok ↔ directionStable C R I := by
  constructor
  · intro st d z hd nz
    obtain ⟨i,hi⟩ := nz
    have H (j : I) : ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b →
        0 ≤ p j + a*d j ∧ ok (p j+a*d j) (C.scale a (z j)) := by
      obtain ⟨b,hb,rb⟩ := radial (z j)
      have pt : 0 < b+|d j|+1 := by positivity
      refine ⟨p j/(b+|d j|+1),div_pos (hp j) pt,fun a ha hle => ?_⟩
      have hl := (le_div_iff₀ pt).mp hle
      have hx : a*b ≤ p j+a*d j := by nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs (d j)) ha.le]
      exact ⟨(mul_nonneg ha.le hb).trans hx,rb _ _ ha hx⟩
    obtain ⟨a,ha,h⟩ := shrink H
    have nn : a*d i ≠ 0 ∨ C.scale a (z i) ≠ C.zero := by
      rcases hi with he|he
      · exact Or.inl (mul_ne_zero ha.ne' he)
      right;intro h0
      have hn := C.quad a (z i) ha.le
      rw [h0,C.qzero] at hn
      exact (mul_neg_of_pos_of_neg (sq_pos_of_pos ha) (C.neg _ he)).ne hn.symm
    have ht := st (fun j => a*d j) (fun j => C.scale a (z j))
      (by rw [← mul_sum,hd,mul_zero]) h ⟨i,nn⟩
    have eq : scoreZ C (fun j => a*d j) (fun j => C.scale a (z j)) = a^2*scoreZ C d z := by
      unfold scoreZ;rw [mul_sum];apply sum_congr rfl;intro j _
      rw [C.lin _ _ ha.le,C.quad _ _ ha.le];ring
    have eq' : squares (fun j => a*d j) = a^2*squares d := by
      simp only [squares,mul_pow,← mul_sum]
    rw [eq,eq',mul_left_comm R] at ht
    exact lt_of_mul_lt_mul_left ht (sq_nonneg a)
  · exact fun st d z hd _ nz => st d z hd nz
end
end Devices

/-! ## Roles -/
namespace Devices
open Finset
noncomputable section
variable {S : Type} {I : Type} [Fintype I]

/-- S indexes symmetric base equilibria. D s m a means that some NONZERO
signed perturbation on the tie support has mass m and quadratic value a.
role H L means a strict asymmetric equilibrium delivers H,L. -/
structure Base (S : Type) where
  D : S → ℝ → ℝ → Prop
  V : S → ℝ
  role : ℝ → ℝ → Prop
  reverse : ∀ h l, role h l → role l h
  homogeneous : ∀ s m a t, D s m a → t ≠ 0 → D s (t*m) (t^2*a)

variable (G : Base S)

def block (s : S) (m a : ℝ) := (m = 0 ∧ a = 0) ∨ G.D s m a

def stableBlocks (s : I → S) (b : I → I → ℝ) :=
  ∀ d a : I → ℝ, (∀ i, block G (s i) (d i) (a i)) →
  (∑ i, d i = 0) → (∃ i, G.D (s i) (d i) (a i)) →
  (∑ i, a i) + (∑ i, ∑ j, d i*d j*b i j) < 0

def assignment (I : Type) [Fintype I] :=
  ∃ (s : I → S) (b : I → I → ℝ) (p : I → ℝ) (v : ℝ),
    (∀ i, b i i = 0) ∧ (∀ i, 0 < p i) ∧ (∑ i, p i = 1) ∧
    (∀ i, p i*G.V (s i)+(∑ j, p j*b i j) = v) ∧
    (∃ i j, i ≠ j ∧ G.role (b i j) (b j i)) ∧ stableBlocks G s b

lemma force (s : I → S) (b : I → I → ℝ) (diag : ∀ i, b i i = 0)
    (st : stableBlocks G s b) (i j : I) (ne : i ≠ j) :
    PD (G.D (s i)) ((b i j+b j i)/2) ∨ PD (G.D (s j)) ((b i j+b j i)/2) := by
  classical
  have z (l : I) (a : ℝ) (ha : G.D (s l) 0 a) : a < 0 := by
    let f := fun k => if k=l then a else 0
    have hs (k : I) : block G (s k) 0 (f k) := by
      by_cases h : k=l
      · subst k;exact Or.inr (by simpa [f] using ha)
      exact Or.inl ⟨rfl,by simp [f,h]⟩
    have t := st (fun _ => 0) f hs (by simp) ⟨l,by simpa [f] using ha⟩
    simpa [f] using t
  apply necessity _ _ _ (G.homogeneous _) (G.homogeneous _) (z i) (z j)
  intro a c ha hc
  let d := fun k => (if k=i then (1:ℝ) else 0) - if k=j then 1 else 0
  let v := fun k => (if k=i then a else 0) + if k=j then c else 0
  have hs (k : I) : block G (s k) (d k) (v k) := by
    by_cases hi : k=i
    · subst k;exact Or.inr (by simpa [d,v,ne] using ha)
    by_cases hj : k=j
    · subst k;exact Or.inr (by simpa [d,v,Ne.symm ne] using hc)
    exact Or.inl (by simp [d,v,hi,hj])
  have t := st d v hs (by simp [d,sum_sub_distrib]) ⟨i,by simpa [d,v,ne] using ha⟩
  simp [d,v,sub_mul,mul_sub,ite_mul,mul_ite,sum_sub_distrib,sum_add_distrib,diag] at t
  linarith

lemma build (s : S) (b : I → I → ℝ) (r : ℝ) (pd : PD (G.D s) r)
    (diag : ∀ i, b i i = 0) (pair : ∀ i j, i ≠ j → b i j+b j i = 2*r) :
    stableBlocks G (fun _ => s) b := by
  intro d a ha hd hne
  rw [meanRole d b r hd diag pair,neg_mul,← sub_eq_add_neg]
  apply sufficiency
  · intro i
    rcases ha i with h|h
    · rw [h.1,h.2]; simp
    exact (pd _ _ h).le
  obtain ⟨i,hi⟩ := hne
  exact ⟨i,pd _ _ hi⟩

def criterion := ∃ s H L, G.role H L ∧ PD (G.D s) ((H+L)/2)

theorem rolesNecessary (h : assignment G I) : criterion G := by
  obtain ⟨s,b,_,_,hd,_,_,_,⟨i,j,ne,role⟩,st⟩ := h
  rcases force G s b hd st i j ne with h|h
  · exact ⟨s i,_,_,role,h⟩
  · exact ⟨s j,_,_,role,h⟩

inductive Label where | a | b | c deriving DecidableEq
open Label
instance : Fintype Label := ⟨{a,b,c},by intro i; cases i <;> simp⟩

def cycle (H L : ℝ) : Label → Label → ℝ
  | a,a | b,b | c,c => 0
  | a,b | b,c | c,a => H
  | _,_ => L

lemma labelSum (f : Label → ℝ) : ∑ i, f i = f a+f b+f c := by
  rw [show (univ : Finset Label) = {a,b,c} from rfl];simp;ring

theorem rolesThree (h : criterion G) : assignment G Label := by
  obtain ⟨s,H,L,role,pd⟩ := h
  have diag : ∀ i, cycle H L i i = 0 := by intro i;cases i <;> rfl
  refine ⟨fun _ => s,cycle H L,fun _ => 1/3,(G.V s+H+L)/3,diag,
    fun _ => by norm_num,by rw [labelSum];norm_num,?_,⟨a,b,by decide,role⟩,?_⟩
  · intro i;rw [labelSum];cases i <;> simp [cycle] <;> ring
  · apply build G s _ _ pd diag
    intro i j ne
    cases i <;> cases j <;> simp_all [cycle] <;> ring

theorem rolesTwo (s : S) (H L : ℝ) (role : G.role H L)
    (pd : PD (G.D s) ((H+L)/2)) (h : G.V s < H) (l : G.V s < L) :
    assignment G Bool := by
  let f : Bool → Bool → ℝ := fun i j => if i=j then 0 else if i then H else L
  let m := (H-G.V s)+(L-G.V s)
  have hm : 0 < m := by unfold m;linarith
  have diag : ∀ i, f i i = 0 := by simp [f]
  have U : (univ : Finset Bool) = {true,false} := by decide
  refine ⟨fun _ => s,f,fun i => if i then (H-G.V s)/m else (L-G.V s)/m,
    (H-G.V s)/m*G.V s+(L-G.V s)/m*H,diag,?_,?_,?_,⟨true,false,by decide,role⟩,?_⟩
  · intro i;cases i <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      apply div_pos _ hm <;> linarith
  · rw [U];simp;rw [← add_div];exact div_self hm.ne'
  · intro i;rw [U];cases i <;> simp [f]; field_simp; ring
  · apply build G s _ _ pd diag
    intro i j ne; cases i <;> cases j <;> simp_all [f] <;> ring
end
end Devices

/-! ## Payoffs -/
namespace Devices
noncomputable section
open Finset
variable {I J : Type} [Fintype I] [Fintype J]

def w (p q : ℝ) (s t : J → ℝ) := fun a => q*t a-p*s a

lemma tie (A : J → J → ℝ) (p q : ℝ) (s t : J → ℝ) (br : mix A t s = mix A s s) :
    q*q*mix A t t-p*q*mix A s t =
      mix A (w p q s t) (w p q s t)+(q-p)*p*mix A s s := by
  have e : mix A (w p q s t) (w p q s t) =
      q*q*mix A t t-p*q*mix A s t-q*p*mix A t s+p*p*mix A s s := by
    simp only [mix,avg,w,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  rw [e,br];ring

def meet (A : J → J → ℝ) (p q : I → ℝ) (a x : I → I → Law J) :=
  avg p q (fun i j => game A (a i j) (x j i))

def returns (A : J → J → ℝ) (a : I → I → Law J) (i j : I) :=
  game A (a i j) (a j i)

def off [DecidableEq I] (b : I → I → ℝ) (i j : I) := if j=i then 0 else b i j

theorem equation2 [DecidableEq I] (A : J → J → ℝ) (p q : I → ℝ)
    (a x : I → I → Law J) (hp : prob p) (hq : prob q) (v : ℝ)
    (balance : ∀ i, ∑ j, p j*returns A a i j = v)
    (br : ∀ i, game A (x i i) (a i i) = game A (a i i) (a i i))
    (same : ∀ i j, i ≠ j → x i j = a i j) :
    let W := fun i => w (p i) (q i) (a i i).val (x i i).val
    meet A q q x x-meet A p q a x =
       (∑ i, mix A (W i) (W i)) +
       ∑ i, ∑ j, (q i-p i)*(q j-p j)*off (returns A a) i j := by
  intro W
  let T := fun i => mix A (W i) (W i)
  let b := returns A a
  have t (i : I) : (∑ j, (q i-p i)*p j*b i j) = (q i-p i)*v := by
    simp only [mul_assoc,← mul_sum,b,balance]
  -- On the diagonal one needs only the linear term, not its square.
  have cell (i j : I) : q i*q j*game A (x i j) (x j i) - p i*q j*game A (a i j) (x j i) =
      (if j=i then T i else 0)+(q i-p i)*p j*b i j+
        (q i-p i)*(q j-p j)*off b i j := by
    by_cases h : j=i
    · subst j; simp only [off,if_pos,mul_zero,add_zero]
      exact tie A _ _ _ _ (br i)
    rw [if_neg h,same i j (Ne.symm h),same j i h]
    simp only [off,if_neg h,b,returns];ring
  unfold meet avg
  simp only [← sum_sub_distrib]
  simp only [cell,sum_add_distrib,t,← sum_mul,sum_sub_distrib,hp.2,hq.2]
  simp [T,b]

theorem equalBest (A : J → J → ℝ) (p q : I → ℝ) (a x : I → I → Law J)
    (hq : prob q) (hp : ∀ i, 0 < p i) (v : ℝ)
    (balance : ∀ i, ∑ j, p j*returns A a i j = v)
    (optimal : ∀ i j t, game A t (a j i) ≤ returns A a i j) :
    meet A q p x a ≤ v ∧ (meet A q p x a = v ↔
      ∀ i j, q i ≠ 0 → game A (x i j) (a j i) = returns A a i j) := by
  let f := fun i j => q i*p j*(returns A a i j-game A (x i j) (a j i))
  have nn (i j : I) : 0 ≤ f i j := mul_nonneg (mul_nonneg (hq.1 _) (hp _).le)
    (sub_nonneg.mpr (optimal _ _ _))
  have e : (∑ i, ∑ j, f i j) = v-meet A q p x a := by
    have eq : (∑ i, ∑ j, q i*p j*returns A a i j) = v := by
      simp only [mul_assoc,← mul_sum,balance,← sum_mul,hq.2,one_mul]
    simp only [f,mul_sub,sum_sub_distrib,eq];rfl
  constructor
  · exact sub_nonneg.mp (e ▸ sum_nonneg (fun i _ => sum_nonneg (fun j _ => nn i j)) :
        0 ≤ v-meet A q p x a)
  constructor
  · intro h i j hi
    rw [h,sub_self] at e
    have r := (sum_eq_zero_iff_of_nonneg (fun i _ => sum_nonneg (fun j _ => nn i j))).mp e i (mem_univ i)
    have z := (sum_eq_zero_iff_of_nonneg (fun j _ => nn i j)).mp r j (mem_univ j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left (mul_ne_zero hi (hp _).ne'))).symm
  · intro h
    have g (i j : I) : f i j = 0 := by
      by_cases hi : q i = 0
      · simp [f,hi]
      simp [f,h i j hi]
    simp only [g,sum_const_zero] at e
    exact (sub_eq_zero.mp e.symm).symm
end
end Devices

/-! ## Tangent -/
namespace Devices
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
def mass (z : J → ℝ) := ∑ a, z a
def inside (s : Law J) (z : J → ℝ) := ∀ a, s.val a = 0 → z a = 0
def Quasi (A : J → J → ℝ) (s : Law J) :=
  ∀ t : Law J, game A t s = game A s s ↔ inside s t.val

lemma massW (s t : Law J) (p q : ℝ) : mass (w p q s.val t.val) = q-p := by
  simp only [mass,w,sum_sub_distrib,← mul_sum,t.property.2,s.property.2,mul_one]

lemma wEq (s t : Law J) (p q : ℝ) (hp : 0 < p) :
    w p q s.val t.val = 0 ↔ q = p ∧ t = s := by
  constructor
  · intro h
    have he := massW s t p q
    rw [h] at he
    have e : q = p := by simp [mass] at he;linarith
    subst q
    refine ⟨rfl,Subtype.ext (funext fun a => mul_left_cancel₀ hp.ne' ?_)⟩
    exact sub_eq_zero.mp (congrFun h a)
  · rintro ⟨rfl,rfl⟩; funext a;simp [w]

lemma scaleMix (A : J → J → ℝ) (z : J → ℝ) (t : ℝ) :
    mix A (fun j => t*z j) (fun j => t*z j) = t^2*mix A z z := by
  simp only [mix,avg,mul_sum]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring

def QForm (A : J → J → ℝ) (b : I → I → ℝ) (W : I → J → ℝ) :=
  (∑ i, mix A (W i) (W i)) + ∑ i, ∑ j, mass (W i)*mass (W j)*b i j

lemma scaleForm (A : J → J → ℝ) (b : I → I → ℝ) (W : I → J → ℝ) (t : ℝ) :
    QForm A b (fun i j => t*W i j) = t^2*QForm A b W := by
  unfold QForm
  rw [mul_add,mul_sum,mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => scaleMix A (W i) t
  apply sum_congr rfl;intro i _
  rw [mul_sum]
  apply sum_congr rfl;intro j _
  simp only [mass,← mul_sum];ring

def reducedESS (A : J → J → ℝ) (b : I → I → ℝ) (p : I → ℝ) (s : I → Law J) :=
  ∀ (q : I → ℝ) (t : I → Law J), prob q →
    (∀ i, game A (t i) (s i) = game A (s i) (s i)) →
    (∃ i, q i ≠ p i ∨ t i ≠ s i) →
    QForm A b (fun i => w (p i) (q i) (s i).val (t i).val) < 0

def tangent (A : J → J → ℝ) (b : I → I → ℝ) (s : I → Law J) :=
  ∀ W : I → J → ℝ, (∀ i, inside (s i) (W i)) → (∑ i, mass (W i) = 0) →
     (∃ i, W i ≠ 0) → QForm A b W < 0

lemma smallShift (p z : ℝ) (h : 0 < p) :
    ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b → 0 < p+a*z := by
  have d : 0 < |z|+1 := by positivity
  refine ⟨p/(|z|+1),div_pos h d,fun a ha hab => ?_⟩
  have := (le_div_iff₀ d).mp hab
  nlinarith [mul_le_mul_of_nonneg_left (neg_le_abs z) ha.le]

theorem tangentIff (A : J → J → ℝ) (b : I → I → ℝ) (p : I → ℝ) (s : I → Law J)
    (hp : prob p) (pos : ∀ i, 0 < p i) (qs : ∀ i, Quasi A (s i)) :
    reducedESS A b p s ↔ tangent A b s := by
  constructor
  · intro h W hw hm nz
    let C := fun i j a => 0 ≤ p i*(s i).val j + a*W i j
    have step (i : I) : ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ c →
        0 < p i+a*mass (W i) ∧ ∀ j, C i j a := by
      have step0 (j : J) : ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ c → C i j a := by
        rcases ((s i).property.1 j).eq_or_lt with e|g
        · exact ⟨1,one_pos,fun _ _ _ => by simp [C,hw i j e.symm,e.symm]⟩
        obtain ⟨c,hc,k⟩ := smallShift _ (W i j) (mul_pos (pos i) g)
        exact ⟨c,hc,fun _ h1 h2 => (k _ h1 h2).le⟩
      obtain ⟨d,hd,k⟩ := smallShift _ (mass (W i)) (pos i)
      have aux (S : Finset J) : ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ c → ∀ j ∈ S, C i j a := by
        classical
        induction S using Finset.induction_on with
        | empty => exact ⟨1,one_pos,by simp⟩
        | @insert j S _ ih =>
          obtain ⟨e,he,m⟩ := ih
          obtain ⟨f,hf,n⟩ := step0 j
          refine ⟨min e f,lt_min he hf,fun a ha hle l hl => ?_⟩
          rcases mem_insert.mp hl with rfl|h'
          · exact n a ha (le_trans hle (min_le_right _ _))
          exact m a ha (le_trans hle (min_le_left _ _)) l h'
      obtain ⟨c,hc,k'⟩ := aux univ
      exact ⟨min d c,lt_min hd hc,fun a ha le =>
        ⟨k _ ha (le.trans (min_le_left _ _)),fun j => k' _ ha (le.trans (min_le_right _ _)) _ (mem_univ j)⟩⟩
    obtain ⟨a,ha,f⟩ := shrink step
    let q := fun i => p i+a*mass (W i)
    have hq : prob q := ⟨fun i => (f i).1.le,by simp [q,sum_add_distrib,← mul_sum,hm,hp.2]⟩
    let t : I → Law J := fun i => ⟨fun j => (p i*(s i).val j+a*W i j)/q i,by
      refine ⟨fun j => div_nonneg ((f i).2 j) (hq.1 i),?_⟩
      simp only [div_eq_mul_inv]; rw [← sum_mul,← div_eq_mul_inv,sum_add_distrib,← mul_sum,← mul_sum,(s i).property.2,mul_one]
      exact div_self (f i).1.ne'⟩
    have br (i : I) := (qs i (t i)).mpr (by
      intro j e; simp [t,e,hw i j e])
    have eq (i : I) : w (p i) (q i) (s i).val (t i).val = fun j => a*W i j := by
      funext j; dsimp [w,t]; rw [mul_div_cancel₀ _ (show q i ≠ 0 from (f i).1.ne')];ring
    obtain ⟨i,hi⟩ := nz
    have diff : q i ≠ p i ∨ t i ≠ s i := by
      by_contra! he
      have e := (wEq (s i) (t i) (p i) (q i) (pos i)).mpr he
      rw [eq] at e
      exact hi (funext fun j => (mul_eq_zero.mp (congrFun e j)).resolve_left ha.ne')
    have ht := h q t hq br ⟨i,diff⟩
    simp_rw [eq] at ht
    rw [scaleForm] at ht
    exact neg_of_mul_neg_right ht (sq_nonneg _)
  · intro h q t hq br nz
    refine h _ (fun i j e => ?_) ?_ ?_
    · simp [w,e,(qs i (t i)).mp (br i) j e]
    · simp [massW,sum_sub_distrib,hp.2,hq.2]
    · obtain ⟨i,g⟩ := nz
      exact ⟨i,fun e => g.elim (fun h => h ((wEq _ _ _ _ (pos i)).mp e).1)
        (fun h => h ((wEq _ _ _ _ (pos i)).mp e).2)⟩

def direction (A : J → J → ℝ) (s : Law J) (m a : ℝ) :=
  ∃ z, inside s z ∧ z ≠ 0 ∧ mass z = m ∧ mix A z z = a

lemma hom (A : J → J → ℝ) (s : Law J) (m a t : ℝ)
    (h : direction A s m a) (ht : t ≠ 0) : direction A s (t*m) (t^2*a) := by
  obtain ⟨z,hz,nz,rfl,rfl⟩ := h
  refine ⟨fun i => t*z i,fun i e => by simp [hz i e],?_,by simp [mass,mul_sum],scaleMix A z t⟩
  intro he
  exact nz (funext fun i => (mul_eq_zero.mp (congrFun he i)).resolve_left ht)

def EqLaw (A : J → J → ℝ) := {s : Law J // ∀ t, game A t s ≤ game A s s}
def strict (A : J → J → ℝ) (x y : Law J) :=
  ∀ z, z ≠ x → game A z y < game A x y

def model (A : J → J → ℝ) : Base (EqLaw A) where
  D := fun s => direction A s.val
  V := fun s => game A s.val s.val
  role := fun H L => ∃ x y, x ≠ y ∧ strict A x y ∧ strict A y x ∧ game A x y = H ∧ game A y x = L
  reverse := by
    rintro h l ⟨x,y,ne,hx,hy,rfl,rfl⟩
    exact ⟨y,x,ne.symm,hy,hx,rfl,rfl⟩
  homogeneous := fun s => hom A s.val

theorem blockIff (A : J → J → ℝ) (s : I → EqLaw A) (b : I → I → ℝ) :
    tangent A b (fun i => (s i).val) ↔ stableBlocks (model A) s b := by
  constructor
  · intro h d a ok hd hn
    obtain ⟨i,z,iz,nz,md,qa⟩ := hn
    have chooseW (j : I) : ∃ v, inside (s j).val v ∧ mass v = d j ∧ mix A v v = a j ∧ (j=i → v ≠ 0) := by
      by_cases he : j=i
      · subst j;exact ⟨z,iz,md,qa,fun _ => nz⟩
      rcases ok j with heq|⟨w,iw,nw,mw,qw⟩
      · exact ⟨0,fun _ _ => rfl,by simp [mass,heq.1],by simp [mix,avg,heq.2],fun h => (he h).elim⟩
      exact ⟨w,iw,mw,qw,fun _ => nw⟩
    choose W hW using chooseW
    have h1 (j : I) := (hW j).2.1
    have h2 (j : I) := (hW j).2.2.1
    have t := h W (fun j => (hW j).1) (by simpa only [h1] using hd)
      ⟨i,(hW i).2.2.2 rfl⟩
    simpa only [QForm,h1,h2] using t
  · intro h W hw hd hn
    apply h (fun i => mass (W i)) (fun i => mix A (W i) (W i)) _ hd
    · obtain ⟨i,hi⟩ := hn
      exact ⟨i,W i,hw i,hi,rfl,rfl⟩
    intro i
    by_cases hz : W i = 0
    · exact Or.inl (by simp [hz,mass,mix,avg])
    exact Or.inr ⟨W i,hw i,hz,rfl,rfl⟩
end
end Devices

/-! ## Convention -/
namespace Devices
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable (A : J → J → ℝ) (p : I → ℝ) (a : I → I → Law J)

def equilibrium :=
  (∀ i j t, game A t (a j i) ≤ returns A a i j) ∧
  ∃ v, ∀ i, ∑ j, p j*returns A a i j = v

def resists :=
  ∀ (q : I → ℝ) (x : I → I → Law J), prob q →
    meet A q p x a = meet A p p a a →
    (q ≠ p ∨ ∃ i j, q i ≠ 0 ∧ x i j ≠ a i j) →
    meet A q q x x < meet A p q a x

def rigid := ∀ i j, i ≠ j → strict A (a i j) (a j i)

omit [DecidableEq I] in
lemma resident (hp : prob p) (v : ℝ)
    (h : ∀ i, ∑ j, p j*returns A a i j = v) : meet A p p a a = v := by
  change ∑ i, ∑ j, p i*p j*returns A a i j = v
  simp only [mul_assoc,← mul_sum,h,← sum_mul,hp.2,one_mul]

lemma difference (hp : prob p) (eq : equilibrium A p a)
    (q : I → ℝ) (t : I → Law J) (hq : prob q)
    (br : ∀ i, game A (t i) (a i i) = game A (a i i) (a i i))
    (x : I → I → Law J) (xt : ∀ i, x i i = t i)
    (same : ∀ i j, i ≠ j → x i j = a i j) :
    meet A q q x x - meet A p q a x =
    QForm A (off (returns A a)) (fun i => w (p i) (q i) (a i i).val (t i).val) := by
  obtain ⟨v,h⟩ := eq.2
  have e := equation2 A p q a x hp hq v h (by simp [xt,br]) same
  simp only [xt] at e
  simpa only [QForm,massW] using e

theorem requiresRigid (hp : prob p) (pos : ∀ i, 0 < p i) (eq : equilibrium A p a)
    (st : resists A p a) : rigid A a := by
  intro i j ne t nt
  apply lt_of_le_of_ne (eq.1 i j t)
  intro tie
  let x := fun r l => if r=i ∧ l=j then t else a r l
  have diff : x i j ≠ a i j := by simpa [x] using nt
  have same (r l : I) : game A (x r l) (a l r) = returns A a r l := by
    dsimp [x];split
    · next h => rw [h.1,h.2];exact tie
    rfl
  obtain ⟨v,h⟩ := eq.2
  have best := (equalBest A p p a x hp pos v h eq.1).2.mpr (fun r l _ => same r l)
  have lower := st p x hp (best.trans (resident A p a hp v h).symm)
    (Or.inr ⟨i,j,(pos i).ne',diff⟩)
  have cell (r l : I) : game A (x r l) (x l r) = game A (a r l) (x l r) := by
    by_cases he : r=i ∧ l=j
    · obtain ⟨rfl,rfl⟩ := he
      have rev : x l r = a l r := by simp [x,Ne.symm ne]
      rw [rev];exact same r l
    rw [show x r l = a r l from if_neg he]
  unfold meet at lower
  simp_rw [cell] at lower
  exact lt_irrefl _ lower

theorem reducedIff (hp : prob p) (pos : ∀ i, 0 < p i) (eq : equilibrium A p a)
    (rig : rigid A a) :
    resists A p a ↔ reducedESS A (off (returns A a)) p (fun i => a i i) := by
  obtain ⟨v,h⟩ := eq.2
  have rv := resident A p a hp v h
  constructor
  · intro st q t hq br nz
    let y := fun i j => if i=j then t i else a i j
    have all (i j : I) : game A (y i j) (a j i) = returns A a i j := by
      by_cases ne : i=j
      · subst j;simpa [y,returns] using br i
      simp [y,ne,returns]
    have best := (equalBest A p q a y hq pos v h eq.1).2.mpr (fun i j _ => all i j)
    have d : q ≠ p ∨ ∃ i j, q i ≠ 0 ∧ y i j ≠ a i j := by
      by_cases e : q=p
      · subst q
        obtain ⟨i,hi⟩ := nz
        exact Or.inr ⟨i,i,(pos i).ne',by simpa [y] using hi⟩
      exact Or.inl e
    have e := difference A p a hp eq q t hq br y (by simp [y]) (by intro i j g;simp [y,g])
    rw [← e,sub_neg]
    exact st q y hq (best.trans rv.symm) d
  · intro st q x hq best nz
    have be := (equalBest A p q a x hq pos v h eq.1).2.mp (best.trans rv)
    let y := fun i j => if q i=0 then a i j else x i j
    have ys (i j : I) (hij : i ≠ j) : y i j = a i j := by
      dsimp [y];split
      · rfl
      next hi => exact Classical.byContradiction fun hn =>
        (rig i j hij _ hn).ne (be i j hi)
    have yb (i : I) : game A (y i i) (a i i) = game A (a i i) (a i i) := by
      dsimp [y];split
      · rfl
      next hi => exact be i i hi
    have d : ∃ i, q i ≠ p i ∨ y i i ≠ a i i := by
      by_contra! hh
      rcases nz with g|⟨i,j,hi,neq⟩
      · exact g (funext fun i => (hh i).1)
      have e : y i j = a i j := by
        by_cases h : i=j
        · subst j;exact (hh i).2
        exact ys _ _ h
      exact neq (by simpa [y,hi] using e)
    have lower := st q (fun i => y i i) hq yb d
    rw [← difference A p a hp eq q _ hq yb y (fun _ => rfl) ys,sub_neg] at lower
    have rm : meet A p q a y = meet A p q a x := by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      by_cases g : q j=0 <;> simp [y,g]
    have mm : meet A q q y y = meet A q q x x := by
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      by_cases g : q j=0 <;> by_cases k : q i=0 <;> simp [y,g,k]
    rwa [rm,mm] at lower
end
end Devices

/-! ## Existence -/
namespace Devices
open Finset Label
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable (A : J → J → ℝ)

def convention (I : Type) [Fintype I] :=
  ∃ (p : I → ℝ) (a : I → I → Law J), prob p ∧ (∀ i, 0 < p i) ∧ equilibrium A p a ∧
    resists A p a ∧ ∃ i j, i ≠ j ∧ a i j ≠ a j i

def allQuasi := ∀ s : EqLaw A, Quasi A s.val

theorem onlyIf (qs : allQuasi A) (h : convention A I) : criterion (model A) := by
  obtain ⟨p,x,hp,pos,eq,st,i,j,ne,neq⟩ := h
  let s : I → EqLaw A := fun i => ⟨x i i,eq.1 i i⟩
  have rig := requiresRigid A p x hp pos eq st
  have re := (reducedIff A p x hp pos eq rig).mp st
  have ta := (tangentIff A _ p (fun i => x i i) hp pos (fun i => qs (s i))).mp re
  have bl := (blockIff A s _).mp ta
  have pd := force _ s _ (by simp [off]) bl i j ne
  simp only [off,ne,Ne.symm ne,if_false] at pd
  have role : (model A).role (returns A x i j) (returns A x j i) :=
    ⟨x i j,x j i,neq,rig i j ne,rig j i (Ne.symm ne),rfl,rfl⟩
  rcases pd with h|h
  · exact ⟨s i,_,_,role,h⟩
  · exact ⟨s j,_,_,role,h⟩

lemma construct (qs : allQuasi A) (s : EqLaw A)
    (x : I → I → Law J) (p : I → ℝ) (hp : prob p) (pos : ∀ i, 0 < p i)
    (diag : ∀ i, x i i = s.val) (rig : rigid A x)
    (bal : ∃ v, ∀ i, ∑ j, p j*returns A x i j = v)
    (roles : ∃ i j, i ≠ j ∧ x i j ≠ x j i)
    (r : ℝ) (pd : PD ((model A).D s) r)
    (pair : ∀ i j, i ≠ j → returns A x i j + returns A x j i = 2*r) :
    convention A I := by
  have eq : equilibrium A p x := by
    refine ⟨?_,bal⟩
    intro i j t
    by_cases h : i=j
    · subst j;simpa only [returns,diag] using (show game A t (s.val) ≤ game A s.val s.val from s.property t)
    by_cases z : t=x i j
    · rw [z];exact le_rfl
    exact (rig i j h t z).le
  refine ⟨p,x,hp,pos,eq,(reducedIff A p x hp pos eq rig).mpr ?_,roles⟩
  have bl := build (model A) s (off (returns A x)) r pd (by simp [off])
    (by intro i j ne;simpa only [off,ne,Ne.symm ne,if_false] using pair i j ne)
  have ta := (blockIff A (fun _ : I => s) _).mpr bl
  simp only [diag]
  exact (tangentIff A _ p (fun _ => s.val) hp pos (fun _ => qs s)).mpr ta

def tri (s x y : Law J) : Label → Label → Law J
  | a,a | b,b | c,c => s
  | a,b | b,c | c,a => x
  | _,_ => y

theorem three (qs : allQuasi A) (h : criterion (model A)) : convention A Label := by
  obtain ⟨s,H,L,⟨x,y,ne,hx,hy,rfl,rfl⟩,pd⟩ := h
  refine construct A qs s (tri s.val x y) (fun _ => 1/3)
    ⟨fun _ => by norm_num,by rw [labelSum];norm_num⟩ (fun _ => by norm_num)
    (by intro i;cases i <;> rfl) ?_ ?_ ⟨a,b,by decide,ne⟩ _ pd ?_
  · intro i j h
    cases i <;> cases j <;> first | exact hx | exact hy | exact (h rfl).elim
  · refine ⟨(game A s.val s.val + game A x y+game A y x)/3,?_⟩
    intro i;rw [labelSum];cases i <;> simp [returns,tri] <;> ring
  · intro i j h
    cases i <;> cases j <;> first | exact (h rfl).elim | (simp [returns,tri];ring)

theorem two (qs : allQuasi A) (s : EqLaw A) (H L : ℝ)
    (role : (model A).role H L) (pd : PD ((model A).D s) ((H+L)/2))
    (h : game A s.val s.val < H) (l : game A s.val s.val < L) : convention A Bool := by
  obtain ⟨x,y,ne,hx,hy,rfl,rfl⟩ := role
  let V := game A s.val s.val
  let r := game A x y-V
  let t := game A y x-V
  have hr : 0 < r := sub_pos.mpr h
  have ht : 0 < t := sub_pos.mpr l
  have hm := add_pos hr ht
  let f := fun i j : Bool => if i=j then s.val else if i then x else y
  have U : (univ : Finset Bool) = {true,false} := by decide
  refine construct A qs s f (fun i => if i then r/(r+t) else t/(r+t)) ⟨?_,?_⟩ ?_
    (by simp [f]) ?_ ?_ ⟨true,false,by decide,ne⟩ _ pd ?_
  · intro i;cases i <;> simp <;> positivity
  · rw [U];simp;rw [← add_div];exact div_self hm.ne'
  · intro i;cases i <;> simp <;> positivity
  · intro i j n;cases i <;> cases j <;> first | exact hx | exact hy | exact (n rfl).elim
  · refine ⟨r/(r+t)*V+t/(r+t)*game A x y,?_⟩
    intro i;rw [U];cases i <;> simp [returns,f,V]; field_simp
    dsimp [r,t,V];ring
  · intro i j n;cases i <;> cases j <;> first | exact (n rfl).elim | (simp [returns,f];ring)

theorem theorem3 (qs : allQuasi A) :
    (∃ (I : Type) (_ : Fintype I), convention A I) ↔ criterion (model A) := by
  classical
  constructor
  · rintro ⟨I,inst,h⟩
    exact onlyIf A qs h
  exact fun h => ⟨Label,inferInstance,three A qs h⟩
end
end Devices

/-! ## Tie -/
namespace Devices
open Finset
noncomputable section
variable {J : Type} [Fintype J]
variable (A : J → J → ℝ) (s : Law J)

def tieBest (t : Law J) := game A t s = game A s s
def tieESS := ∀ t, tieBest A s t → t ≠ s → game A t t < game A s t
def Z := {z : J → ℝ // ∃ (r : ℝ) (t : Law J), 0 ≤ r ∧ tieBest A s t ∧
    z = fun j => r*(t.val j-s.val j)}

def point (r : ℝ) (t : Law J) (hr : 0 ≤ r) (ht : tieBest A s t) : Z A s :=
  ⟨_,r,t,hr,ht,rfl⟩
def orig : Z A s := point A s 0 s le_rfl rfl
lemma origVal : (orig A s).val = 0 := by funext j; simp [orig,point]

def zscale (c : ℝ) (z : Z A s) : Z A s := by
  refine ⟨fun j => max c 0*z.val j,?_⟩
  obtain ⟨r,t,hr,ht,hz⟩ := z.property
  exact ⟨max c 0*r,t,mul_nonneg (le_max_right _ _) hr,ht,by rw [hz];funext j;ring⟩

def actual (hs : tieESS A s) : Cone (Z A s) where
  zero := orig A s
  l := fun z => mix A s.val z.val
  q := fun z => mix A z.val z.val
  lzero := by simp [origVal,mix,avg]
  qzero := by simp [origVal,mix,avg]
  neg := by
    intro z ne
    obtain ⟨r,t,hr,ht,hz⟩ := z.property
    have h : z.val ≠ 0 := fun g => ne (Subtype.ext (g.trans (origVal A s).symm))
    have hp : 0 < r := by
      rcases hr.eq_or_lt with g|g
      · exact (h (by rw [hz];funext j;simp [← g])).elim
      exact g
    have nt : t ≠ s := by
      intro e;subst t;apply h;rw [hz];funext j;simp
    rw [hz,scaleMix]
    apply mul_neg_of_pos_of_neg (sq_pos_of_pos hp)
    have he : mix A (fun j => t.val j-s.val j) (fun j => t.val j-s.val j) =
       game A t t-game A s t-game A t s+game A s s := by
      simp only [game,mix,avg,← sum_add_distrib,← sum_sub_distrib]
      apply sum_congr rfl;intro i _
      apply sum_congr rfl;intro j _
      ring
    rw [he,show game A t s = _ from ht]
    linarith [hs t ht nt]
  scale := zscale A s
  lin := by
    intro a z ha
    simp only [zscale,max_eq_left ha,mix,avg,mul_sum]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  quad := by
    intro a z ha
    simp only [zscale,max_eq_left ha,scaleMix]

def ok (q : ℝ) (z : Z A s) :=
   ∃ t, tieBest A s t ∧ z.val = fun j => q*(t.val j-s.val j)

lemma radial (hs : tieESS A s) (z : Z A s) :
    ∃ b : ℝ, 0 ≤ b ∧ ∀ a q : ℝ, 0 < a → a*b ≤ q → ok A s q ((actual A s hs).scale a z) := by
  obtain ⟨b,t,hb,ht,hz⟩ := z.property
  refine ⟨b,hb,?_⟩
  intro a q ha hle
  have eq : ((actual A s hs).scale a z).val = fun j => a*b*(t.val j-s.val j) := by
    simp only [actual,zscale,max_eq_left ha.le,hz,mul_assoc]
  by_cases e : a*b=0
  · exact ⟨s,rfl,by rw [eq];simp [e]⟩
  have hq : 0 < q := lt_of_lt_of_le (lt_of_le_of_ne (mul_nonneg ha.le hb) (Ne.symm e)) hle
  let r := a*b/q
  have hr : 0 ≤ r := by unfold r; positivity
  have h1 : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hq).mpr hle)
  let y : Law J := ⟨fun j => r*t.val j+(1-r)*s.val j,by
    refine ⟨fun i => add_nonneg (mul_nonneg hr (t.property.1 i)) (mul_nonneg h1 (s.property.1 i)),?_⟩
    rw [sum_add_distrib,← mul_sum,← mul_sum,s.property.2,t.property.2];ring⟩
  have hy : game A y s = r*game A t s+(1-r)*game A s s := by
    simp only [game,mix,avg,y,mul_sum,← sum_add_distrib]
    apply sum_congr rfl;intro i _
    apply sum_congr rfl;intro j _
    ring
  refine ⟨y,?_,?_⟩
  · unfold tieBest;rw [hy,show game A t s = _ from ht];ring
  rw [eq];funext j;dsimp [y,r];field_simp;ring

lemma tieExpansion (t : Law J) (h : tieBest A s t) (p q : ℝ) (hq : 0 ≤ q) (hs : tieESS A s) :
    let z := point A s q t hq h
    mix A (w p q s.val t.val) (w p q s.val t.val) =
      (q-p)^2*game A s s+((q-p)*(actual A s hs).l z+(actual A s hs).q z) := by
  intro z
  have h0 : game A t s - game A s s = 0 := sub_eq_zero.mpr h
  suffices mix A (w p q s.val t.val) (w p q s.val t.val) =
      (q-p)^2*game A s s+((q-p)*(actual A s hs).l z+(actual A s hs).q z)
      +(q-p)*q*(game A t s-game A s s) by rw [this,h0];ring
  simp only [w,actual,z,point,game,mix,avg,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _
  ring
end
end Devices

/-! ## Repertoire -/
namespace Devices
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
variable (A : J → J → ℝ) (s : Law J) (hs : tieESS A s)
    (b : I → I → ℝ) (p : I → ℝ) (ρ : ℝ)

omit [DecidableEq I] in
lemma formEq (hs : tieESS A s) (diag : ∀ i, b i i = 0)
    (pair : ∀ i j, i ≠ j → b i j + b j i = 2*ρ)
    (hp : prob p) (q : I → ℝ) (t : I → Law J) (hq : prob q)
    (ht : ∀ i, tieBest A s (t i)) :
    let z := fun i => point A s (q i) (t i) (hq.1 i) (ht i)
    let d := fun i => q i-p i
    QForm A b (fun i => w (p i) (q i) s.val (t i).val) < 0 ↔
      scoreZ (actual A s hs) d z < (ρ-game A s s)*squares d := by
  intro z d
  have hd : ∑ i, d i = 0 := by simp [d,sum_sub_distrib,hq.2,hp.2]
  have e (i : I) : mix A (w (p i) (q i) s.val (t i).val) (w (p i) (q i) s.val (t i).val) =
      d i^2*game A s s+(d i*(actual A s hs).l (z i)+(actual A s hs).q (z i)) :=
    tieExpansion A s (t i) (ht i) _ _ _ hs
  have r := meanRole d b ρ hd diag pair
  unfold QForm
  simp only [e,massW]
  rw [show (∑ i, ∑ j, (q i-p i)*(q j-p j)*b i j) = _ from r]
  rw [sum_add_distrib,← sum_mul]
  unfold scoreZ squares
  constructor <;>intro a <;> linarith

lemma samePoint (q : ℝ) (hq : 0 < q) (t : Law J) (ht : tieBest A s t) :
    point A s q t hq.le ht = orig A s ↔ t=s := by
  constructor
  · intro h
    have e := congrArg Subtype.val h
    rw [origVal] at e
    exact Subtype.ext (funext fun j =>
      sub_eq_zero.mp ((mul_eq_zero.mp (congrFun e j)).resolve_left hq.ne'))
  · intro g;subst t;apply Subtype.ext;rw [origVal];funext j;simp [point]

omit [DecidableEq I] in
lemma coneEquiv (hs : tieESS A s) (diag : ∀ i, b i i = 0)
    (pair : ∀ i j, i ≠ j → b i j+b j i=2*ρ) (hp : prob p) (pos : ∀ i, 0 < p i) :
    reducedESS A b p (fun _ => s) ↔ feasibleStable (actual A s hs) p (ρ-game A s s) (ok A s) := by
  constructor
  · intro st d z hd avail nz
    let q := fun i => p i+d i
    have hq : prob q := ⟨fun i => (avail i).1,by simp [q,sum_add_distrib,hp.2,hd]⟩
    choose t ht e using fun i => (avail i).2
    have pt (i : I) : point A s (q i) (t i) (hq.1 i) (ht i) = z i :=
      Subtype.ext (e i).symm
    have he : (fun i => q i-p i) = d := by funext i;dsimp [q];ring
    have diff : ∃ i, q i ≠ p i ∨ t i ≠ s := by
      obtain ⟨i,hi⟩ := nz
      refine ⟨i,?_⟩
      by_contra! h
      have h0 : d i=0 := by rw [← he];exact sub_eq_zero.mpr h.1
      refine hi.elim (fun g => g h0) (fun g => g ?_)
      change z i=orig A s
      rw [← pt i]
      apply Subtype.ext;rw [origVal];funext j;simp [point,h.2]
    have out := (formEq A s b p ρ hs diag pair hp q t hq ht).mp (st q t hq ht diff)
    simpa only [he,pt] using out
  · intro st q t hq ht diff
    let z := fun i => point A s (q i) (t i) (hq.1 i) (ht i)
    apply (formEq A s b p ρ hs diag pair hp q t hq ht).mpr
    apply st _ z
    · simp [sum_sub_distrib,hp.2,hq.2]
    · intro i;rw [add_sub_cancel]
      exact ⟨hq.1 i,t i,ht i,rfl⟩
    obtain ⟨i,hi⟩ := diff
    refine ⟨i,?_⟩
    by_contra! h
    have e := sub_eq_zero.mp h.1
    have hq' : 0 < q i := e.symm ▸ pos i
    have gg := (samePoint A s (q i) hq' (t i) (ht i)).mp h.2
    exact hi.elim (fun g => g e) (fun g => g gg)

theorem theorem4 (hs : tieESS A s) (a : I → I → Law J)
    (hp : prob p) (pos : ∀ i, 0 < p i) (eq : equilibrium A p a)
    (rig : rigid A a) (tieRule : ∀ i, a i i=s)
    (pair : ∀ i j, i ≠ j → returns A a i j + returns A a j i=2*ρ)
    (G g r : ℝ) (hr : r^2=1) (hG : peak (actual A s hs) r G)
    (hg : peak (actual A s hs) (-r) g) (hle : g ≤ G) (sz : 2 ≤ Fintype.card I) :
    resists A p a ↔ ((Fintype.card I : ℝ)-1)*G+g < Fintype.card I*(ρ-game A s s) := by
  have m (i j : I) (ne : i ≠ j) : off (returns A a) i j+off (returns A a) j i=2*ρ := by
    simpa [off,ne,Ne.symm ne] using pair i j ne
  rw [reducedIff A p a hp pos eq rig]
  simp only [tieRule]
  rw [coneEquiv A s _ p ρ hs (by simp [off]) m hp pos,
    fullSupport _ _ pos _ _ (radial A s hs),coneThreshold _ G g _ r hr hG hg hle sz]
end
end Devices

/-! ## Attain -/
namespace Devices
open Finset
noncomputable section
variable {J : Type} [Fintype J] (A : J → J → ℝ) (s : Law J)

def rays := Set.range (fun z : Z A s => z.val)

lemma rayClosed : IsClosed (rays A s) := by
  have ch : rays A s =
      {z | mass z = 0} ∩ {z | mix A z s.val = 0} ∩
      ⋂ i : J, ⋂ (_ : s.val i = 0), {z | 0 ≤ z i} := by
    ext z
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq]
    constructor
    · rintro ⟨⟨y,r,t,hr,ht,rfl⟩,rfl⟩
      refine ⟨⟨?_,?_⟩,?_⟩
      · simp [mass,← mul_sum,sum_sub_distrib,t.property.2,s.property.2]
      · have e : mix A (fun j => r*(t.val j-s.val j)) s.val = r*(game A t s-game A s s) := by
          simp only [mix,game,avg,← sum_sub_distrib,mul_sum]
          apply sum_congr rfl;intro i _
          apply sum_congr rfl;intro j _
          ring
        rw [e,show game A t s = _ from ht];ring
      intro j h
      simpa [h] using mul_nonneg hr (t.property.1 j)
    · rintro ⟨⟨hm,hz⟩,hp⟩
      have st (j : J) : ∃ b : ℝ, 0 < b ∧ ∀ a : ℝ, 0 < a → a ≤ b → 0 ≤ s.val j+a*z j := by
        rcases (s.property.1 j).eq_or_lt with h|h
        · exact ⟨1,one_pos,fun a ha _ => add_nonneg (s.property.1 j) (mul_nonneg ha.le (hp j h.symm))⟩
        obtain ⟨c,hc,k⟩ := smallShift _ (z j) h
        exact ⟨c,hc,fun _ a b => (k _ a b).le⟩
      obtain ⟨a,ha,f⟩ := shrink st
      let t : Law J := ⟨fun j => s.val j+a*z j,f,by
        rw [sum_add_distrib,s.property.2,← mul_sum,show ∑ j, z j = 0 from hm];ring⟩
      have ht : tieBest A s t := by
        simpa [tieBest,game,t,hz] using linear A s.val z a 0
      exact ⟨point A s a⁻¹ t (by positivity) ht,by funext j;dsimp [point,t];field_simp;ring⟩
  rw [ch]
  refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
  · apply isClosed_eq _ continuous_const
    unfold mass;fun_prop
  · apply isClosed_eq _ continuous_const
    unfold mix avg;fun_prop
  · exact isClosed_iInter fun i => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_apply i)

lemma attained (hs : tieESS A s) (r : ℝ) : ∃ g, peak (actual A s hs) r g := by
  let Q := fun z => mix A z z
  let L := fun z => r*mix A s.val z
  let C := actual A s hs
  have hQ : Continuous Q := by unfold Q mix avg;fun_prop
  have hL : Continuous L := by unfold L mix avg;fun_prop
  let U := Metric.sphere (0 : J → ℝ) 1 ∩ rays A s
  have compact : IsCompact U := (isCompact_sphere _ _).inter_right (rayClosed A s)
  have neg (v : J → ℝ) (hv : v ∈ U) : Q v < 0 := by
    obtain ⟨h,⟨z,rfl⟩⟩ := hv
    apply C.neg z
    intro he
    rw [he,show C.zero = orig A s from rfl] at h; dsimp only at h; rw [origVal] at h
    simp at h
  have ht : ContinuousOn (fun z => L z/(-Q z)) U :=
    hL.continuousOn.div hQ.neg.continuousOn (fun z hz => (neg_pos.mpr (neg z hz)).ne')
  obtain ⟨b,hb⟩ := compact.bddAbove_image ht
  let R := max b 0
  let T := Metric.closedBall (0 : J → ℝ) R ∩ rays A s
  have c : IsCompact T := (isCompact_closedBall _ _).inter_right (rayClosed A s)
  have zero : (0 : J → ℝ) ∈ T := ⟨Metric.mem_closedBall_self (le_max_right _ _),orig A s,origVal A s⟩
  obtain ⟨v,hv,g⟩ := c.exists_isMaxOn ⟨_,zero⟩ (hL.add hQ).continuousOn
  have h0 : 0 ≤ L v+Q v := by
    have h : L 0+Q 0 ≤ L v+Q v := g zero
    simpa [L,Q,mix,avg] using h
  refine ⟨L v+Q v,?_,?_⟩
  · intro z
    change L z.val+Q z.val ≤ _
    by_cases he : ‖z.val‖ ≤ R
    · exact g ⟨by simpa [Metric.mem_closedBall] using he,z,rfl⟩
    have hn : R < ‖z.val‖ := lt_of_not_ge he
    have pos : 0 < ‖z.val‖ := lt_of_le_of_lt (le_max_right _ _) hn
    let w := C.scale ‖z.val‖⁻¹ z
    have hw : w.val = ‖z.val‖⁻¹ • z.val := by
      dsimp [w,C,actual,zscale];rw [max_eq_left (by positivity)];rfl
    have hu : w.val ∈ U := by
      refine ⟨?_,w,rfl⟩
      rw [Metric.mem_sphere,dist_zero_right,hw,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ pos.ne']
    have le : L w.val/(-Q w.val) ≤ b := hb ⟨_,hu,rfl⟩
    have h := (div_lt_iff₀ (neg_pos.mpr (neg _ hu))).mp
      (lt_of_le_of_lt (le.trans (le_max_left b 0)) hn)
    have hq : Q w.val = ‖z.val‖⁻¹^2*Q z.val := C.quad _ z (by positivity)
    have hl : L w.val = ‖z.val‖⁻¹*L z.val := by
      change r*C.l (C.scale _ z) = _*(r*C.l z)
      rw [C.lin _ _ (by positivity)];ring
    rw [hl,hq] at h
    field_simp at h
    linarith
  · obtain ⟨z,hz⟩ := hv.2
    dsimp only at hz
    exact ⟨z,by change L z.val+Q z.val = _;rw [hz]⟩
end
end Devices

/-! ## Nash -/
namespace Devices
open Finset
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]
variable (A : J → J → ℝ) (p : I → ℝ) (a : I → I → Law J)

def nash := ∀ (q : I → ℝ) (x : I → I → Law J), prob q → meet A q p x a ≤ meet A p p a a

theorem nashIff (hp : prob p) (pos : ∀ i, 0 < p i) :
    nash A p a ↔ equilibrium A p a := by
  classical
  constructor
  · intro h
    let v := meet A p p a a
    have h0 (i : I) (x : I → I → Law J) :
        ∑ j, p j*game A (x i j) (a j i) ≤ v := by
      have hq : prob (pure i) := (unitLaw i).property
      have r := h (pure i) x hq
      simpa [v,meet,avg,pure,ite_mul] using r
    let r := fun i => ∑ j, p j*returns A a i j
    have upper (i : I) : r i ≤ v := h0 i a
    have bal (i : I) : r i = v := by
      by_contra e
      have lt := sum_lt_sum (s := univ) (fun j _ => mul_le_mul_of_nonneg_left (upper j) (hp.1 j))
        ⟨i,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (upper i) e) (pos i)⟩
      rw [← sum_mul,hp.2,one_mul] at lt
      have eq : ∑ j, p j*r j = v := by simp only [v,r,meet,returns,avg,mul_sum,mul_assoc]
      exact lt_irrefl v (eq ▸ lt)
    refine ⟨?_,v,bal⟩
    intro i j t
    by_contra! gt
    let x := fun l k => if k=j then t else a l k
    have he (k : I) : p k*returns A a i k ≤ p k*game A (x i k) (a k i) := by
      by_cases e : k=j
      · subst k;simpa [x] using mul_le_mul_of_nonneg_left gt.le (hp.1 j)
      simp [x,e,returns]
    have less : r i < ∑ k, p k*game A (x i k) (a k i) := by
      apply sum_lt_sum (fun k _ => he k)
      exact ⟨j,mem_univ _,by simpa [x] using mul_lt_mul_of_pos_left gt (pos j)⟩
    rw [bal] at less
    exact (h0 i x).not_gt less
  · rintro ⟨h,⟨v,b⟩⟩ q x hq
    rw [resident A p a hp v b]
    exact (equalBest A p q a x hq pos v b h).1

def fullESS (A : J → J → ℝ) (I : Type) [Fintype I] :=
  ∃ (p : I → ℝ) (a : I → I → Law J), prob p ∧ (∀ i, 0 < p i) ∧ nash A p a ∧
    resists A p a ∧ ∃ i j, i ≠ j ∧ a i j ≠ a j i

theorem fullIff : fullESS A I ↔ convention A I := by
  constructor
  · rintro ⟨q,x,hq,pos,h,g⟩
    exact ⟨q,x,hq,pos,(nashIff A q x hq pos).mp h,g⟩
  · rintro ⟨q,x,hq,pos,h,g⟩
    exact ⟨q,x,hq,pos,(nashIff A q x hq pos).mpr h,g⟩

theorem fullTheorem3 (qs : allQuasi A) :
    (∃ (I : Type) (_ : Fintype I), fullESS A I) ↔ criterion (model A) := by
  simp only [fullIff]
  exact theorem3 A qs

theorem fullTheorem4 [DecidableEq I] (s : Law J) (hs : tieESS A s)
    (hp : prob p) (pos : ∀ i, 0 < p i) (eq : equilibrium A p a)
    (rig : rigid A a) (tieRule : ∀ i, a i i=s) (ρ : ℝ)
    (pair : ∀ i j, i ≠ j → returns A a i j + returns A a j i=2*ρ)
    (sz : 2 ≤ Fintype.card I) :
    ∃ gp gm, peak (actual A s hs) 1 gp ∧ peak (actual A s hs) (-1) gm ∧
    (nash A p a ∧ resists A p a ↔
     (↑(Fintype.card I)-1)*max gp gm + min gp gm < Fintype.card I*(ρ-game A s s)) := by
  obtain ⟨gp,pg⟩ := attained A s hs 1
  obtain ⟨gm,mg⟩ := attained A s hs (-1)
  refine ⟨gp,gm,pg,mg,?_⟩
  rw [and_iff_right ((nashIff A p a hp pos).mpr eq)]
  rcases le_total gm gp with h|h
  · rw [max_eq_left h,min_eq_right h]
    exact theorem4 A s p ρ hs a hp pos eq rig tieRule pair gp gm 1 (by norm_num) pg mg h sz
  · rw [max_eq_right h,min_eq_left h]
    exact theorem4 A s p ρ hs a hp pos eq rig tieRule pair gm gp (-1) (by norm_num) mg
      (by simpa using pg) h sz
end
end Devices

/-! ## Criteria -/
namespace Devices
open Finset
noncomputable section
variable {J : Type} [Fintype J] [DecidableEq J]
variable (A : J → J → ℝ)

def pureQuasi :=
  ∀ (s : EqLaw A) j, game A (unitLaw j) s.val = game A s.val s.val → 0 < s.val.val j

theorem convertQuasi (h : pureQuasi A) : allQuasi A := by
  intro s t
  have supp (u : Law J) (hu : game A u s.val = game A s.val s.val)
      (j : J) (hj : 0 < u.val j) :
      game A (unitLaw j) s.val = game A s.val s.val := by
    have e := (pureFeasible (fun _ : Unit => (1:ℝ)) A s.val s.property () u (Or.inr hu) j hj).1
    exact e.resolve_left one_ne_zero
  constructor
  · intro hu j hj
    by_contra hn
    have g := h s j (supp t hu j (lt_of_le_of_ne (t.property.1 j) (Ne.symm hn)))
    exact g.ne' hj
  · intro inside'
    rw [← leftGame A t s.val]
    have each (j : J) : t.val j*game A (unitLaw j) s.val = t.val j*game A s.val s.val := by
      rcases (s.val.property.1 j).eq_or_lt with he|hp
      · rw [inside' j he.symm,zero_mul,zero_mul]
      rw [supp _ rfl j hp]
    simp only [each,← sum_mul,t.property.2,one_mul]

omit [DecidableEq J] in
lemma matrixPD (s : EqLaw A) (ρ : ℝ) :
    PD ((model A).D s) ρ ↔
    ∀ z : J → ℝ, inside s.val z → z ≠ 0 →
    0 < ∑ i, ∑ j, z i*z j*(ρ-(A i j+A j i)/2) := by
  have eq (z : J → ℝ) : (∑ i, ∑ j, z i*z j*(ρ-(A i j+A j i)/2)) =
      ρ*(mass z)^2-mix A z z := by
    have hm : (∑ i, ∑ j, z i*z j*ρ) = ρ*(mass z)^2 := by
      simp only [mass,← sum_mul,← mul_sum,sq]
      ring
    have h := rev z A
    have g (i j : J) : z i*z j*(ρ-(A i j+A j i)/2) =
        z i*z j*ρ-(z i*z j*A i j+z i*z j*A j i)*(1/2) := by ring
    simp only [g,sum_sub_distrib,← sum_mul,sum_add_distrib] at *
    unfold mix avg
    unfold avg at h
    rw [h]
    linarith
  constructor
  · intro h z iz nz
    rw [eq,sub_pos]
    exact h _ _ ⟨z,iz,nz,rfl,rfl⟩
  · rintro h m a ⟨z,iz,nz,rfl,rfl⟩
    exact sub_pos.mp ((eq z) ▸ h z iz nz : 0 < ρ*(mass z)^2-mix A z z)

def paperCriterion :=
    ∃ (s : EqLaw A) (x y : Law J), x ≠ y ∧ strict A x y ∧ strict A y x ∧
      ∀ z : J → ℝ, inside s.val z → z ≠ 0 →
      0 < ∑ i, ∑ j, z i*z j*((game A x y+game A y x)/2-(A i j+A j i)/2)

omit [DecidableEq J] in
lemma translate : criterion (model A) ↔ paperCriterion A := by
  constructor
  · rintro ⟨s,H,L,⟨x,y,ne,hx,hy,rfl,rfl⟩,pd⟩
    exact ⟨s,x,y,ne,hx,hy,(matrixPD A s _).mp pd⟩
  · rintro ⟨s,x,y,ne,hx,hy,pd⟩
    exact ⟨s,_,_,⟨x,y,ne,hx,hy,rfl,rfl⟩,(matrixPD A s _).mpr pd⟩

theorem existence (qs : pureQuasi A) :
    ((∃ (I : Type) (_ : Fintype I), fullESS A I) ↔ paperCriterion A) ∧
    (paperCriterion A → fullESS A Label) := by
  have q := convertQuasi A qs
  exact ⟨(fullTheorem3 A q).trans (translate A),fun h => (fullIff A).mpr (three A q ((translate A).mpr h))⟩
end
end Devices

#print axioms Devices.proposition1
#print axioms Devices.theorem1
#print axioms Devices.pairDelta
#print axioms Devices.criticalShare
#print axioms Devices.payoff
#print axioms Devices.proposition2
#print axioms Devices.theorem2
#print axioms Devices.smallInvader
#print axioms Devices.supported
#print axioms Devices.corollary1
#print axioms Devices.allSignals
#print axioms Devices.corollary2
#print axioms Devices.proposition3
#print axioms Devices.thresholdShare
#print axioms Devices.equation2
#print axioms Devices.existence
#print axioms Devices.two
#print axioms Devices.fullIff
#print axioms Devices.attained
#print axioms Devices.fullTheorem4
#print axioms Devices.theoremA
