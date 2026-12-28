import Wirsing.PrimeMean
import Mathlib.Analysis.PSeries

/-!
# Orthogonality across prime moduli

We use just one signed sum of the centered weights. Testing its
square against the mean gives an estimate uniform enough for the
last step of the argument.
-/

set_option autoImplicit false

namespace BoundedDifferences
open Finset Filter Real
open scoped Topology
noncomputable section

def V (q : ℕ) : Seq := ∑ a ∈ Ioo 0 q, ((q : ℝ)/a) • hit q a
def U (q : ℕ) : Seq := V q - μ (V q) • (1 : Seq)

lemma coprime_mem {q a : ℕ} (hq : q.Prime) (ha : a ∈ Ioo 0 q) : a.Coprime q := by
  obtain ⟨h,h'⟩ := mem_Ioo.mp ha
  exact (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt h h')).symm

lemma μ_V_mul (h : Seq) (q : ℕ) :
    μ (V q * h) = ∑ a ∈ Ioo 0 q, (q : ℝ)/a * μ (hit q a * h) := by
  simp only [V, sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul]

private lemma μ_V_cross {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    μ (V q * V r) = μ (V q) * μ (V r) := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have : NeZero r := ⟨hr.ne_zero⟩
  rw [μ_V_mul]
  conv_rhs => lhs; unfold V; rw [map_sum]
  rw [sum_mul]
  apply sum_congr rfl
  intro a ha
  rw [map_smul, smul_eq_mul, mul_assoc]
  congr 1
  rw [mul_comm (hit q a), μ_V_mul, V, map_sum, mul_sum]
  apply sum_congr rfl
  intro b hb
  rw [μ_hit_mul ((Nat.coprime_primes hr hq).mpr (Ne.symm hne)) (coprime_mem hr hb)
    (coprime_mem hq ha), map_smul, smul_eq_mul]
  ring

private lemma μ_U_cross (q r : ℕ) :
    μ (U q * U r) = μ (V q * V r) - μ (V q) * μ (V r) := by
  simp only [U, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_sub, map_smul, smul_eq_mul, μ_one]
  ring

lemma μ_U_mul_zero {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hne : q ≠ r) :
    μ (U q * U r) = 0 := by rw [μ_U_cross, μ_V_cross hq hr hne, sub_self]

lemma μ_U_mul {h : Seq} (hh : μ h = 0) (q : ℕ) : μ (U q * h) = μ (V q * h) := by
  simp only [U, sub_mul, smul_mul_assoc, one_mul, map_sub, map_smul, smul_eq_mul, hh,
    mul_zero, sub_zero]

private lemma μ_V_diag {q : ℕ} (hq : q.Prime) :
    μ (V q * V q) = ((q : ℝ)^2 / (q-1 : ℝ)) * ∑ a ∈ Ioo 0 q, 1 / (a : ℝ)^2 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  rw [μ_V_mul, mul_sum]
  apply sum_congr rfl
  intro a ha
  have e : hit q a * V q = ((q : ℝ) / a) • hit q a := by
    rw [V, mul_sum, sum_eq_single_of_mem a ha]
    · rw [mul_smul_comm]
      congr 1
      funext p
      simp only [Pi.mul_apply, hit]
      split <;> simp
    · intro b hb hne
      funext p
      have ha' := (mem_Ioo.mp ha).2
      have hb' := (mem_Ioo.mp hb).2
      by_cases h : a*p ≡ 1 [MOD q]
      · have hn : ¬ b*p ≡ 1 [MOD q] := fun h' => hne (hit_unique hb' ha' h' h)
        simp [hit, hn]
      · simp [hit,h]
  rw [e, map_smul, smul_eq_mul, μ_hit (coprime_mem hq ha), Nat.totient_prime hq,
    Nat.cast_sub hq.one_lt.le, Nat.cast_one]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

private def variance : ℝ := 2 * ∑' n : ℕ, 1 / (n : ℝ)^2

private lemma variance_nonneg : 0 ≤ variance := by
  apply mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
  exact tsum_nonneg fun n => by positivity

private lemma μ_U_bound {q : ℕ} (hq : q.Prime) :
    μ (U q * U q) ≤ variance * q := by
  have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have b : (q : ℝ)^2 / (q-1 : ℝ) ≤ 2*q := by
    rw [div_le_iff₀ (by linarith : 0 < (q : ℝ) - 1)]
    nlinarith
  have hs := (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2 : ℕ))).sum_le_tsum
    (Ioo 0 q) (fun _ _ => by positivity)
  rw [μ_U_cross, μ_V_diag hq]
  apply (sub_le_self _ (mul_self_nonneg _)).trans
  refine (mul_le_mul b hs (by positivity) (by positivity)).trans ?_
  unfold variance
  exact le_of_eq (by ring)

private def Small (f : Seq) : Prop := ∃ K : ℝ, ∀ p : ℕ, p.Prime → |f p| ≤ K

private lemma Small.sub {u v : Seq} (h : Small u) (k : Small v) : Small (u-v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  exact ⟨a+b, fun p hp => (abs_sub _ _).trans (add_le_add (ha p hp) (hb p hp))⟩

private lemma Small.smul {u : Seq} (h : Small u) (c : ℝ) : Small (c • u) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨|c| * a,fun p hp => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left (ha p hp) (abs_nonneg _)

private lemma small_sum (s : Finset ℕ) (u : ℕ → Seq) (h : ∀ a, Small (u a)) :
    Small (∑ a ∈ s, u a) := by
  unfold Small at h
  choose K hK using h
  refine ⟨∑ a ∈ s, K a,fun p hp => ?_⟩
  rw [Finset.sum_apply]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => hK a p hp)

private lemma small_U (q : ℕ) : Small (U q) := by
  apply Small.sub
  · apply small_sum
    intro a
    apply Small.smul
    refine ⟨1,fun p _ => ?_⟩
    simp only [hit]
    split <;> simp
  · apply Small.smul
    exact ⟨1,fun p _ => by simp⟩

private lemma μ_sq_nonneg {u : Seq} (h : Small u) : 0 ≤ μ (u*u) := by
  obtain ⟨K,hK⟩ := h
  apply μ_nonneg (K := K*K) (fun p _ => mul_self_nonneg (u p))
  intro p hp
  rw [abs_mul]
  exact mul_self_le_mul_self (abs_nonneg _) (hK p hp)

private lemma μ_sq_bound {h : Seq} {K : ℝ} (hh : ∀ p : ℕ, p.Prime → |h p| ≤ K) :
    μ (h*h) ≤ K*K := by
  have h' (p : ℕ) (hp : p.Prime) : h p * h p ≤ K*K := by
    simpa only [← abs_mul, abs_of_nonneg (mul_self_nonneg (h p))] using
      mul_self_le_mul_self (abs_nonneg _) (hh p hp)
  have h₀ : 0 ≤ μ ((fun _ => K*K) - h*h) := by
    apply μ_nonneg (K := K*K)
    · exact fun p hp => sub_nonneg.mpr (h' p hp)
    · intro p hp
      simp only [Pi.sub_apply, Pi.mul_apply, abs_of_nonneg (sub_nonneg.mpr (h' p hp))]
      exact sub_le_self _ (mul_self_nonneg _)
  rwa [map_sub, μ_const, sub_nonneg] at h₀

private def signOf (x : ℝ) : ℝ := if x < 0 then -1 else 1

private lemma sign_sq (x : ℝ) : signOf x * signOf x = 1 := by
  unfold signOf
  split <;> norm_num

private lemma sign_mul (x : ℝ) : signOf x * x = |x| := by
  unfold signOf
  split
  · next h => simp [abs_of_neg h]
  · next h => simp [abs_of_nonneg (not_lt.mp h)]

private def test (h : Seq) (M : ℕ) : Seq :=
  ∑ q ∈ M.primesLE, signOf (μ (U q * h)) • U q

private lemma μ_test_mul (h : Seq) (M : ℕ) :
    μ (test h M * h) = ∑ q ∈ M.primesLE, |μ (U q * h)| := by
  simp only [test, sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul, sign_mul]

private lemma μ_test_bound (h : Seq) (M : ℕ) :
    μ (test h M * test h M) ≤ variance * M * M.primesLE.card := by
  rw [test, sum_mul_sum, map_sum]
  calc
    _ ≤ ∑ _q ∈ M.primesLE, variance * M := by
      apply sum_le_sum
      intro q hq
      obtain ⟨lq,pq⟩ := Nat.mem_primesLE.mp hq
      rw [map_sum, sum_eq_single_of_mem q hq]
      · rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, sign_sq, one_mul]
        exact (μ_U_bound pq).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast lq)
          variance_nonneg)
      · intro r hr hne
        rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul,
          μ_U_mul_zero pq (Nat.mem_primesLE.mp hr).2 hne.symm, smul_zero, smul_zero]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

private lemma μ_square_test {h : Seq} {K : ℝ} (hh : ∀ p : ℕ, p.Prime → |h p| ≤ K)
    (N : ℝ) (M : ℕ) :
    2*N*(∑ q ∈ M.primesLE, |μ (U q * h)|) ≤ N^2*(K*K) + variance*M*M.primesLE.card := by
  have ht : Small (test h M) := small_sum _ _ fun q => (small_U q).smul _
  have hs : Small h := ⟨K,hh⟩
  have v := μ_sq_nonneg ((hs.smul N).sub ht)
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_eq_mul,
    mul_comm h (test h M)] at v
  rw [← μ_test_mul]
  nlinarith only [v, mul_le_mul_of_nonneg_left (μ_sq_bound hh) (sq_nonneg N),
    μ_test_bound h M]

lemma tendsto_step {m : ℕ} (hm : 0 < m) :
    Tendsto (fun N : ℕ => m*N) atTop atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_mul_of_pos_left _ hm) tendsto_id

private lemma primes_sparse (c : ℝ) :
    ∀ᶠ M : ℕ in atTop, c * M.primesLE.card ≤ (M : ℝ) := by
  have h := (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  have ht : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually h, (tendsto_log_atTop.comp ht).eventually
    (eventually_ge_atTop (|c| * (log 4 + 1))), ht.eventually (eventually_gt_atTop 1)] with M hM hl ho
  rw [Nat.primesLE_card_eq_primeCounting]
  simp only [Nat.floor_natCast] at hM
  change |c| * (log 4 + 1) ≤ log M at hl
  have pos := log_pos (show 1 < (M : ℝ) from ho)
  apply (mul_le_mul_of_nonneg_right (le_abs_self c) (Nat.cast_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_left hM (abs_nonneg c)).trans
  rw [← mul_div_assoc, div_le_iff₀ pos, ← mul_assoc, mul_comm (M : ℝ)]
  exact mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg M)

/-- Each fixed stretch m costs the same bound once N is large enough for that m. -/
theorem primes_estimate {g h : Seq} {B K : ℝ} (hh : ∀ p : ℕ, p.Prime → |h p| ≤ K)
    (hmean : μ h = 0) (happrox : ∀ q : ℕ, q.Prime → |g q - μ (V q * h)| ≤ B)
    {m : ℕ} (hm : 0 < m) :
    ∀ᶠ N : ℕ in atTop, (∑ p ∈ (m*N).primesLE, |g p|) ≤ (K*K + 1) * N := by
  have sparse := (tendsto_step hm).eventually (primes_sparse ((2*B + variance*m)*m))
  filter_upwards [sparse, eventually_gt_atTop 0] with N hn hN
  have mpos : (0 : ℝ) < m := by positivity
  have npos : (0 : ℝ) < N := by positivity
  have count : (2*B + variance*m) * (m*N).primesLE.card ≤ (N : ℝ) := by
    apply le_of_mul_le_mul_left _ mpos
    change (2*B + variance*m)*m*(m*N).primesLE.card ≤ ((m*N : ℕ) : ℝ) at hn
    rw [Nat.cast_mul] at hn
    linear_combination hn
  have cmp : (∑ q ∈ (m*N).primesLE, |g q|) ≤ B*(m*N).primesLE.card +
      ∑ q ∈ (m*N).primesLE, |μ (U q * h)| := by
    rw [mul_comm B, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_le_sum
    intro q hq
    rw [μ_U_mul hmean]
    have hq' := happrox q (Nat.mem_primesLE.mp hq).2
    linarith only [hq', abs_sub_abs_le_abs_sub (g q) (μ (V q * h))]
  have aux := μ_square_test hh N (m*N)
  rw [Nat.cast_mul] at aux
  apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 2*N by positivity)
  have hpos : 0 ≤ (N : ℝ)^2*(K*K+1) := mul_nonneg (sq_nonneg _) (add_nonneg (mul_self_nonneg K) zero_le_one)
  linear_combination 2*(N:ℝ)*cmp + aux + (N:ℝ)*count + hpos

end
end BoundedDifferences
