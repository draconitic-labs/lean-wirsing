import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A mean invariant under all positive integer dilations

The functional is defined linearly on the whole space for convenience.
The normalization, order and invariance statements below use it only
on convergent or eventually bounded real sequences.
-/

set_option autoImplicit false

namespace BoundedDifferences

open Filter Finset
open scoped Topology
noncomputable section

abbrev Seq := ℕ → ℝ

private def convergent (F : Filter ℕ) : Submodule ℝ Seq where
  carrier := {u | ∃ x, Tendsto u F (𝓝 x)}
  zero_mem' := ⟨0, tendsto_const_nhds⟩
  add_mem' := by
    rintro f g ⟨x,hx⟩ ⟨y,hy⟩
    exact ⟨x+y,hx.add hy⟩
  smul_mem' := by
    rintro c f ⟨x,hx⟩
    exact ⟨c*x,hx.const_mul c⟩

private def limitMap (F : Filter ℕ) [F.NeBot] : convergent F →ₗ[ℝ] ℝ where
  toFun u := limUnder F u.val
  map_add' u v := tendsto_nhds_unique (tendsto_nhds_limUnder (u+v).property)
    ((tendsto_nhds_limUnder u.property).add (tendsto_nhds_limUnder v.property))
  map_smul' c u := tendsto_nhds_unique (tendsto_nhds_limUnder (c • u).property)
    ((tendsto_nhds_limUnder u.property).const_mul c)

private def along := Ultrafilter.of (atTop : Filter ℕ)

private def extLimit : Seq →ₗ[ℝ] ℝ :=
  (limitMap (along : Filter ℕ)).exists_extend.choose

private lemma evalLimit {u : Seq} {x : ℝ} (h : Tendsto u (along : Filter ℕ) (𝓝 x)) :
    extLimit u = x := by
  let v : convergent (along : Filter ℕ) := ⟨u,x,h⟩
  have e : extLimit u = limitMap (along : Filter ℕ) v :=
    DFunLike.congr_fun (limitMap (along : Filter ℕ)).exists_extend.choose_spec v
  exact e.trans (tendsto_nhds_unique (tendsto_nhds_limUnder v.property) h)

private lemma extLimit_abs {u : Seq} {B : ℝ} (hu : ∀ᶠ n in atTop, |u n| ≤ B) :
    |extLimit u| ≤ B := by
  have mem : Set.Icc (-B) B ∈ Ultrafilter.map u along := by
    rw [Ultrafilter.mem_map]
    exact Ultrafilter.of_le (atTop : Filter ℕ) (hu.mono fun _ h => abs_le.mp h)
  obtain ⟨x,hx,lim⟩ := isCompact_Icc.ultrafilter_le_nhds' (Ultrafilter.map u along) mem
  rw [Ultrafilter.coe_map] at lim
  rw [evalLimit (show Tendsto u (along : Filter ℕ) (𝓝 x) from lim)]
  exact abs_le.mpr hx

private def dilation (a : ℕ) : Seq →ₗ[ℝ] Seq where
  toFun u n := u (a*n)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Average over the first k bases, taking each exponent from 0 to n−1. -/
private def box (n : ℕ) : ℕ → Seq →ₗ[ℝ] Seq
  | 0 => LinearMap.id
  | k+1 => (n : ℝ)⁻¹ • ∑ j ∈ range n, (dilation ((k+1)^j)).comp (box n k)

private lemma box_step (n k : ℕ) (u : Seq) (x : ℕ) :
    box n (k+1) u x = (∑ j ∈ range n, box n k u ((k+1)^j * x)) / n := by
  simp only [box, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply, Finset.sum_apply,
    LinearMap.comp_apply, smul_eq_mul, div_eq_inv_mul, dilation, LinearMap.coe_mk, AddHom.coe_mk]

private lemma average_bound {n : ℕ} (hn : 0 < n) {u : Seq} {B : ℝ}
    (hu : ∀ j, |u j| ≤ B) : |(∑ j ∈ range n, u j) / n| ≤ B := by
  rw [abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0 : ℝ) < n)]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa [mul_comm] using (sum_le_sum (s := range n) fun j _ => hu j)

private lemma box_bound {n : ℕ} (hn : 0 < n) (k : ℕ) {u : Seq} {B : ℝ} {m : ℕ}
    (hu : ∀ i ≥ m, |u i| ≤ B) (x : ℕ) (hx : m ≤ x) : |box n k u x| ≤ B := by
  induction k generalizing x with
  | zero => exact hu x hx
  | succ k ih =>
    rw [box_step]
    exact average_bound hn fun j => ih _ (hx.trans (Nat.le_mul_of_pos_left _ (by positivity)))

private lemma box_const {n : ℕ} (hn : 0 < n) (k : ℕ) (b : ℝ) (x : ℕ) :
    box n k (fun _ => b) x = b := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [box_step]
    simp only [ih, sum_const, card_range, nsmul_eq_mul]
    exact mul_div_cancel_left₀ _ (by positivity)

private lemma box_commute (n k a x : ℕ) (u : Seq) :
    box n k (fun i => u (a*i)) x = box n k u (a*x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [box_step, box_step]
    exact congrArg (· / (n : ℝ)) (sum_congr rfl fun j _ => by rw [ih, mul_left_comm a])

private lemma box_shift {n a : ℕ} (hn : 0 < n) (ha : 0 < a) {u : Seq} {B : ℝ} {m : ℕ}
    (hu : ∀ i ≥ m, |u i| ≤ B) (k : ℕ) (hk : a ≤ k) (x : ℕ) (hx : m ≤ x) :
    |box n k (fun i => u (a*i) - u i) x| ≤ (B+B)/n := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    rw [box_step]
    rcases eq_or_lt_of_le hk with eq|lt
    · subst a
      let w := fun j => box n k u ((k+1)^j*x)
      have e (j : ℕ) :
          box n k (fun i => u ((k+1)*i) - u i) ((k+1)^j*x) = w (j+1) - w j := by
        change box n k ((fun i => u ((k+1)*i)) - u) _ = _
        rw [map_sub, Pi.sub_apply, box_commute]
        simp only [w, pow_succ', mul_assoc]
      simp only [e, sum_range_sub, abs_div, Nat.abs_cast]
      have b (j : ℕ) : |w j| ≤ B :=
        box_bound hn k hu _ (hx.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (b _) (b _)))
        (Nat.cast_nonneg _)
    · exact average_bound hn fun j =>
        ih (by omega) _ (hx.trans (Nat.le_mul_of_pos_left _ (by positivity)))

private def boxes : Seq →ₗ[ℝ] Seq where
  toFun u n := box n n u n
  map_add' u v := funext fun _ => by rw [map_add]; rfl
  map_smul' c u := funext fun _ => by rw [map_smul]; rfl

def mean : Seq →ₗ[ℝ] ℝ := extLimit.comp boxes

lemma mean_abs_le {u : Seq} {B : ℝ} (hu : ∀ᶠ n in atTop, |u n| ≤ B) :
    |mean u| ≤ B := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 hu
  apply extLimit_abs
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop 1] with n h hn
  exact box_bound hn n hm _ h

lemma mean_const (b : ℝ) : mean (fun _ => b) = b := by
  apply evalLimit
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (box_const hn n b n).symm

lemma mean_limit {u : Seq} {b : ℝ} (hu : Tendsto u atTop (𝓝 b)) : mean u = b := by
  by_contra ne
  have pos : 0 < |mean u - b| := abs_pos.mpr (sub_ne_zero.mpr ne)
  let ε := |mean u-b| / 2
  have hε : 0 < ε := half_pos pos
  have small := mean_abs_le (u := u - fun _ => b)
    ((Metric.tendsto_nhds.1 hu ε hε).mono fun n hn => by
      rw [Real.dist_eq] at hn
      exact hn.le)
  rw [map_sub, mean_const] at small
  unfold ε at small
  linarith

lemma mean_shift {u : Seq} {B : ℝ} (hu : ∀ᶠ n in atTop, |u n| ≤ B) {a : ℕ} (ha : 0 < a) :
    mean (fun n => u (a*n)) = mean u := by
  rw [← sub_eq_zero, ← map_sub]
  apply evalLimit
  apply Tendsto.mono_left _ (Ultrafilter.of_le _)
  obtain ⟨m,hm⟩ := eventually_atTop.1 hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h := (tendsto_const_div_atTop_nhds_zero_nat (B+B)).eventually (gt_mem_nhds hε)
  filter_upwards [eventually_ge_atTop m,eventually_ge_atTop a,h] with n hmn han hn
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (box_shift (ha.trans_le han) ha hm n han n hmn) hn

end
end BoundedDifferences
