import Wirsing.Mean
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Logarithmically weighted averages on the primes

The prime number theorem in progressions gives the inner products
of indicator functions. We also need dilation at a rational cutoff.
-/

set_option autoImplicit false

namespace BoundedDifferences
open Filter Finset Real
open scoped Topology
noncomputable section

lemma mean_nonneg {u : Seq} {B : ℝ} (hu : ∀ᶠ n in atTop, 0 ≤ u n ∧ u n ≤ B) :
    0 ≤ mean u := by
  have aux := mean_abs_le (u := u - fun _ => B) (B := B) (hu.mono fun n h => by
    simp only [Pi.sub_apply, abs_le]
    constructor <;> linarith [h.1, h.2])
  rw [map_sub, mean_const, abs_le] at aux
  linarith [aux.1]

def weighted : Seq →ₗ[ℝ] Seq where
  toFun u N := (∑ p ∈ N.primesLE, u p * log p) / N
  map_add' u v := by
    funext N
    simp only [Pi.add_apply, add_mul, sum_add_distrib, add_div]
  map_smul' c u := by
    funext N
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, ← mul_sum, mul_div_assoc]

def μ : Seq →ₗ[ℝ] ℝ := mean.comp weighted

lemma weighted_apply (u : Seq) (N : ℕ) :
    weighted u N = (∑ p ∈ N.primesLE, u p * log p) / N := rfl

lemma theta_bound (N : ℕ) : ∑ p ∈ N.primesLE, log p ≤ log 4 * N := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]
  exact Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N)

lemma weighted_bound {u : Seq} {K : ℝ} (hu : ∀ p : ℕ, p.Prime → |u p| ≤ K) (N : ℕ) :
    |weighted u N| ≤ K * log 4 := by
  have hk : 0 ≤ K := le_trans (abs_nonneg _) (hu 2 Nat.prime_two)
  by_cases hN : N = 0
  · simp only [weighted_apply, hN, Nat.cast_zero, div_zero, abs_zero]
    positivity
  rw [weighted_apply, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0 : ℝ) < N), mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_left (theta_bound N) hk)
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  rw [abs_mul, abs_of_nonneg (log_natCast_nonneg p)]
  exact mul_le_mul_of_nonneg_right (hu p (Nat.mem_primesLE.mp hp).2) (log_natCast_nonneg _)

lemma μ_nonneg {u : Seq} {K : ℝ} (hn : ∀ p : ℕ, p.Prime → 0 ≤ u p)
    (hu : ∀ p : ℕ, p.Prime → |u p| ≤ K) : 0 ≤ μ u := by
  apply mean_nonneg (B := K * log 4)
  refine Eventually.of_forall fun N => ⟨?_,(le_abs_self _).trans (weighted_bound hu N)⟩
  rw [weighted_apply]
  exact div_nonneg (sum_nonneg fun p hp =>
    mul_nonneg (hn p (Nat.mem_primesLE.mp hp).2) (log_natCast_nonneg _)) (Nat.cast_nonneg N)

@[simp] lemma μ_one : μ 1 = 1 := by
  apply mean_limit
  refine (Chebyshev.tendsto_theta_div_atTop.comp tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp [weighted_apply, Chebyshev.theta_eq_sum_primesLE_log]

@[simp] lemma μ_const (b : ℝ) : μ (fun _ => b) = b := by
  have e : (fun _ : ℕ => b) = b • (1 : Seq) := by ext; simp
  rw [e, map_smul, μ_one, smul_eq_mul, mul_one]

lemma μ_congr {u v : Seq} (h : ∀ p : ℕ, p.Prime → u p = v p) : μ u = μ v := by
  apply congrArg mean
  funext n
  rw [weighted_apply, weighted_apply]
  exact congrArg (· / (n : ℝ)) (sum_congr rfl fun p hp => by rw [h p (Nat.mem_primesLE.mp hp).2])

/-- Rationally dilating the cutoff changes the normalization by the same factor. -/
lemma rational_cut {u : Seq} {K : ℝ} (hu : ∀ p : ℕ, p.Prime → |u p| ≤ K)
    {a q : ℕ} (ha : 0 < a) (hq : 0 < q) :
    mean (fun N => (∑ p ∈ (q*N/a).primesLE, u p * log p) / (N : ℝ)) =
      (q : ℝ) / a * μ u := by
  let v : Seq := fun N => (∑ p ∈ (q*N/a).primesLE, u p * log p) / (N : ℝ)
  have hk : 0 ≤ K := le_trans (abs_nonneg _) (hu 2 Nat.prime_two)
  have hb : ∀ᶠ N in atTop, |v N| ≤ K * log 4 * q := by
    filter_upwards [eventually_gt_atTop 0] with N hn
    have hn' : (0 : ℝ) < N := by exact_mod_cast hn
    unfold v
    rw [abs_div, Nat.abs_cast, div_le_iff₀ hn']
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ p ∈ (q*N/a).primesLE, K * log p := by
        apply sum_le_sum
        intro p hp
        rw [abs_mul, abs_of_nonneg (log_natCast_nonneg p)]
        exact mul_le_mul_of_nonneg_right (hu p (Nat.mem_primesLE.mp hp).2) (log_natCast_nonneg _)
      _ ≤ K * (log 4 * (↑(q*N/a) : ℝ)) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (theta_bound _) hk
      _ ≤ K * log 4 * q * (N : ℝ) := by
        rw [← mul_assoc, mul_assoc (K * log 4)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact_mod_cast Nat.div_le_self (q*N) a
  have ev : (fun n => v (a*n)) = ((q : ℝ)/a) • (fun n => weighted u (q*n)) := by
    funext n
    have h : q*(a*n)/a = q*n := by rw [mul_left_comm, Nat.mul_div_cancel_left _ ha]
    simp only [v, h, Pi.smul_apply, smul_eq_mul, weighted_apply, Nat.cast_mul]
    by_cases hn : n = 0
    · simp [hn]
    have qa : (q : ℝ) ≠ 0 := by positivity
    have aa : (a : ℝ) ≠ 0 := by positivity
    field_simp
  change mean v = _
  rw [← mean_shift hb ha, ev, map_smul, smul_eq_mul,
    mean_shift (Eventually.of_forall (weighted_bound hu)) hq]
  rfl

/-- A reduced residue class, indexed by its multiplicative inverse. -/
def hit (q a : ℕ) : Seq := fun p => if a*p ≡ 1 [MOD q] then 1 else 0

lemma inverse_exists {q a : ℕ} (h : a.Coprime q) : ∃ b, a*b ≡ 1 [MOD q] := by
  obtain ⟨z,hz,hz'⟩ := Nat.chineseRemainder h 0 1
  obtain ⟨b,rfl⟩ := Nat.modEq_zero_iff_dvd.mp hz
  exact ⟨b,hz'⟩

lemma inverse_coprime {a p q : ℕ} (h : a*p ≡ 1 [MOD q]) : p.Coprime q :=
  Nat.coprime_of_mul_modEq_one a (by rwa [mul_comm])

lemma hit_unique {q p a b : ℕ} (ha : a < q) (hb : b < q)
    (h : a*p ≡ 1 [MOD q]) (h' : b*p ≡ 1 [MOD q]) : a = b :=
  (Nat.ModEq.cancel_right_of_coprime (inverse_coprime h).symm (h.trans h'.symm)).eq_of_lt_of_lt ha hb

private def residue (q a : ℕ) : Seq := fun p => if p ≡ a [MOD q] then 1 else 0

private lemma μ_residue {q a : ℕ} [NeZero q] (h : a.Coprime q) :
    μ (residue q a) = (q.totient : ℝ)⁻¹ := by
  apply mean_limit
  refine ((Chebyshev.tendsto_sum_log_prime_modEq_div_atTop h).comp
    tendsto_natCast_atTop_atTop).congr fun n => ?_
  simp only [Function.comp_apply, Nat.floor_natCast, weighted_apply,
    Nat.primesLE_eq_filter_Ioc_zero, sum_filter, residue]
  simp [ite_mul, ite_and]

private lemma hit_as_residue {q a b : ℕ} (h : a*b ≡ 1 [MOD q]) :
    hit q a = residue q b := by
  have e (p : ℕ) : a*p ≡ 1 [MOD q] ↔ p ≡ b [MOD q] :=
    ⟨fun hp => Nat.ModEq.cancel_left_of_coprime (Nat.coprime_of_mul_modEq_one b h).symm
      (hp.trans h.symm), fun hp => (hp.mul_left a).trans h⟩
  funext p
  simp only [hit, residue, e]

lemma μ_hit {q a : ℕ} [NeZero q] (h : a.Coprime q) :
    μ (hit q a) = (q.totient : ℝ)⁻¹ := by
  obtain ⟨b,hb⟩ := inverse_exists h
  rw [hit_as_residue hb, μ_residue (inverse_coprime hb)]

lemma μ_hit_mul {q r a b : ℕ} [NeZero q] [NeZero r] (h : q.Coprime r)
    (ha : a.Coprime q) (hb : b.Coprime r) :
    μ (hit q a * hit r b) = μ (hit q a) * μ (hit r b) := by
  obtain ⟨x,hx⟩ := inverse_exists ha
  obtain ⟨y,hy⟩ := inverse_exists hb
  obtain ⟨z,hq,hr⟩ := Nat.chineseRemainder h x y
  have hz : z.Coprime (q*r) := Nat.coprime_mul_iff_right.mpr
    ⟨inverse_coprime ((hq.mul_left a).trans hx), inverse_coprime ((hr.mul_left b).trans hy)⟩
  have e : hit q a * hit r b = residue (q*r) z := by
    rw [hit_as_residue ((hq.mul_left a).trans hx), hit_as_residue ((hr.mul_left b).trans hy)]
    funext p
    simp only [Pi.mul_apply, residue, ← Nat.modEq_and_modEq_iff_modEq_mul h]
    by_cases h₁ : p ≡ z [MOD q] <;> by_cases h₂ : p ≡ z [MOD r] <;> simp [h₁, h₂]
  rw [e, μ_residue hz, μ_hit ha, μ_hit hb, Nat.totient_mul h, Nat.cast_mul, mul_inv]

end
end BoundedDifferences
