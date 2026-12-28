import Wirsing.Bessel
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-!
# Approximation by the sum over distinct prime divisors

The excess logarithm counts powers beyond the first. Its mean over
any fixed reduced progression has an eventual bound independent of
both the step and the offset.
-/

set_option autoImplicit false

namespace BoundedDifferences
open Filter Finset Real ArithmeticFunction
open scoped Topology
noncomputable section

def AdditiveOnCoprime (g : Seq) : Prop :=
  ∀ a > 0, ∀ b > 0, Nat.Coprime a b → g (a*b) = g a + g b

structure Controlled (g : Seq) (K D : ℝ) : Prop where
  add : AdditiveOnCoprime g
  step : ∀ k : ℕ, 0 < k → |g (k+1) - g k| ≤ D
  size : ∀ k : ℕ, 0 < k → |g k| ≤ K*Real.log k
  nonneg : 0 ≤ K
  step_nonneg : 0 ≤ D

lemma AdditiveOnCoprime.one {g : Seq} (h : AdditiveOnCoprime g) : g 1 = 0 := by
  simpa using (h 1 one_pos 1 one_pos (by decide)).symm

def A (g : Seq) (n : ℕ) := ∑ p ∈ n.primeFactors, g p
def logs : Seq := fun n => Real.log n
def excess (n : ℕ) : ℝ := Real.log n - A logs n
def restWeight (d : ℕ) : ℝ := if d.Prime then 0 else vonMangoldt d

lemma restWeight_nonneg (d : ℕ) : 0 ≤ restWeight d := by
  unfold restWeight
  split
  · exact le_rfl
  · exact vonMangoldt_nonneg

lemma excess_eq (n : ℕ) : excess n = ∑ d ∈ n.divisors, restWeight d := by
  rw [excess, A, Nat.primeFactors_eq_to_filter_divisors_prime,
    ← vonMangoldt_sum, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d _
  by_cases h : d.Prime
  · simp [restWeight, h, vonMangoldt_apply_prime h, logs]
  · simp [restWeight, h]

lemma excess_nonneg (n : ℕ) : 0 ≤ excess n := by
  rw [excess_eq]
  exact sum_nonneg fun d _ => restWeight_nonneg d

lemma A_mul {a b : ℕ} (hc : a.Coprime b) (g : Seq) : A g (a*b) = A g a + A g b := by
  rw [A, hc.primeFactors_mul, sum_union hc.disjoint_primeFactors]
  rfl

lemma excess_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : a.Coprime b) :
    excess (a*b) = excess a + excess b := by
  simp only [excess, A_mul hc, Nat.cast_mul, log_mul (by positivity : (a : ℝ) ≠ 0)
    (by positivity : (b : ℝ) ≠ 0)]
  ring

variable {g : Seq} {K D : ℝ}

lemma Controlled.approx (H : Controlled g K D) (n : ℕ) (hn : 0 < n) :
    |g n - A g n| ≤ 3*K * excess n := by
  revert hn
  refine Nat.recOnPrimeCoprime (by simp) ?_ ?_ n
  · intro p j hp _
    rcases j with _ | _ | j
    · simp [A, H.add.one, excess]
    · simp [A, hp, excess, logs]
    have e := H.size (p^(j+2)) (pow_pos hp.pos _)
    rw [Nat.cast_pow, log_pow] at e
    simp only [A, excess, logs, Nat.primeFactors_prime_pow (by omega : j+2 ≠ 0) hp,
      sum_singleton, Nat.cast_pow, log_pow]
    apply (abs_sub _ _).trans
    apply (add_le_add e (H.size p hp.pos)).trans
    push_cast
    have nl := log_natCast_nonneg p
    have hK := H.nonneg
    nlinarith only [show 0 ≤ (j : ℝ)*K*Real.log p by positivity]
  · intro a b ha hb hc ia ib _
    have pa : 0 < a := by omega
    have pb : 0 < b := by omega
    rw [H.add a pa b pb hc, A_mul hc, excess_mul pa pb hc, mul_add, add_sub_add_comm]
    exact (abs_add_le _ _).trans (add_le_add (ia pa) (ib pb))

lemma Controlled.sum_size (H : Controlled g K D) (n : ℕ) : |A g n| ≤ K * Real.log n := by
  apply (abs_sum_le_sum_abs _ _).trans
  have e := sub_nonneg.mp (excess_nonneg n)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e H.nonneg)
  rw [A, mul_sum]
  exact sum_le_sum fun p hp => H.size p (Nat.pos_of_mem_primeFactors hp)

lemma A_prime_mul {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (g : Seq) :
    A g (q*k) = A g k + (if q ∣ k then 0 else g q) := by
  unfold A
  rw [Nat.primeFactors_mul hq.ne_zero hk.ne', hq.primeFactors]
  rw [singleton_union]
  by_cases h : q ∣ k
  · rw [ite_eq_left h, add_zero, insert_eq_of_mem (hq.mem_primeFactors h hk.ne')]
  · rw [ite_eq_right h, sum_insert (by simpa [hq, hk.ne'] using h), add_comm]

lemma excess_prime_mul {q k : ℕ} (hq : q.Prime) (hk : 0 < k) :
    excess (q*k) = excess k + (if q ∣ k then Real.log q else 0) := by
  have hp := hq.pos
  unfold excess
  rw [A_prime_mul hq hk, Nat.cast_mul, log_mul (by positivity) (by positivity)]
  unfold logs
  split <;> ring

/-- Number of terms divisible by d in a progression of length N. -/
def count (a b N d : ℕ) := #{k ∈ range N | d ∣ a*k+b}

lemma count_zero {a b N d : ℕ} (hc : a.Coprime b) (h : ¬a.Coprime d) :
    count a b N d = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro k hk
  exact h (Nat.Coprime.of_dvd_right (mem_filter.mp hk).2
    ((Nat.coprime_mul_left_add_right _ _ _).mpr hc))

private lemma multiple_class {a d : ℕ} (hc : a.Coprime d) (hd : 0 < d) (b : ℕ) :
    ∃ v : ℕ, ∀ k : ℕ, d ∣ a*k+b ↔ k ≡ v [MOD d] := by
  obtain ⟨x,hx⟩ := inverse_exists hc
  let v := x*((d-1)*b)
  have hv : a*v+b ≡ 0 [MOD d] := by
    have h : a*v ≡ (d-1)*b [MOD d] := by
      simpa only [v,mul_assoc,one_mul] using hx.mul_right ((d-1)*b)
    apply (h.add_right b).trans
    have eq : (d-1)*b + b = d*b := by rw [← Nat.succ_mul, show (d-1).succ = d by omega]
    rw [eq]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right d b)
  refine ⟨v,fun k => ?_⟩
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => Nat.ModEq.cancel_left_of_coprime hc.symm
    (Nat.ModEq.add_right_cancel' b (h.trans hv.symm)),
    fun h => ((h.mul_left a).add_right b).trans hv⟩

lemma count_bounds {a d : ℕ} (hc : a.Coprime d) (hd : 0 < d) (b N : ℕ) :
    N/d ≤ count a b N d ∧ count a b N d ≤ N/d+1 := by
  obtain ⟨v,hv⟩ := multiple_class hc hd b
  have he : count a b N d = N.count (· ≡ v [MOD d]) := by
    simp only [count, Nat.count_eq_card_filter_range, hv]
  rw [he, Nat.count_modEq_card _ hd]
  split <;> omega

lemma count_upper {a b d : ℕ} (hc : a.Coprime b) (hd : 0 < d) (N : ℕ) :
    (count a b N d : ℝ) ≤ N / (d : ℝ) + 1 := by
  by_cases ha : a.Coprime d
  · have e : ((N/d : ℕ) : ℝ) ≤ (N : ℝ) / d := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < d)]
      exact_mod_cast Nat.div_mul_le_self N d
    apply le_trans _ (add_le_add_left e 1)
    exact_mod_cast (count_bounds ha hd b N).2
  · rw [count_zero hc ha, Nat.cast_zero]
    positivity

lemma count_diff {a b a' b' d : ℕ} (hc : a.Coprime b) (hc' : a'.Coprime b')
    (he : a.Coprime d ↔ a'.Coprime d) (hd : 0 < d) (N : ℕ) :
    |(count a b N d : ℝ) - count a' b' N d| ≤ 1 := by
  by_cases h : a.Coprime d
  · obtain ⟨l,u⟩ := count_bounds h hd b N
    obtain ⟨l',u'⟩ := count_bounds (he.mp h) hd b' N
    rw [abs_le]
    constructor
    · have hc : (count a' b' N d : ℝ) ≤ count a b N d + 1 := by
        exact_mod_cast (show count a' b' N d ≤ count a b N d + 1 by omega)
      linarith only [hc]
    · rw [sub_le_iff_le_add]
      exact_mod_cast (show count a b N d ≤ 1 + count a' b' N d by omega)
  · simp [count_zero hc h, count_zero hc' (mt he.mpr h)]

/-- Exchange the sum over a progression and the sum over its divisors. -/
lemma exchange (a b N : ℕ) (s : Finset ℕ) (w : Seq) :
    (∑ k ∈ range N, ∑ d ∈ s with d ∣ a*k+b, w d) =
      ∑ d ∈ s, count a b N d * w d := by
  simp only [sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  rfl

lemma step_bound {a b N k : ℕ} (hb : b ≤ a) (hk : k ∈ range N) : a*k+b ≤ a*N :=
  (Nat.add_le_add (le_refl _) hb).trans (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (mem_range.mp hk))

lemma sum_excess (a b N : ℕ) (hb : 0 < b) (hl : b ≤ a) :
    (∑ k ∈ range N, excess (a*k+b)) = ∑ d ∈ Ioc 0 (a*N), count a b N d * restWeight d := by
  rw [← exchange]
  apply sum_congr rfl
  intro k hk
  rw [excess_eq]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  have hpos : 0 < a*k+b := by positivity
  have ub := step_bound hl hk
  simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hpos,(Nat.le_of_dvd hpos h.1).trans ub⟩,h.1⟩,
    fun h => ⟨h.2,hpos.ne'⟩⟩

lemma sum_A {a b N M : ℕ} (hb : 0 < b) (hl : b ≤ a) (hM : a*N ≤ M) (g : Seq) :
    (∑ k ∈ range N, A g (a*k+b)) = ∑ p ∈ M.primesLE, count a b N p * g p := by
  rw [← exchange]
  apply sum_congr rfl
  intro k hk
  unfold A
  apply sum_congr _ (fun _ _ => rfl)
  ext p
  have hpos : 0 < a*k+b := by positivity
  have ub := (step_bound hl hk).trans hM
  simp only [Nat.mem_primeFactors, mem_filter, Nat.mem_primesLE]
  exact ⟨fun h => ⟨⟨(Nat.le_of_dvd hpos h.2.1).trans ub,h.1⟩,h.2.1⟩,
    fun h => ⟨h.1.2,h.2,hpos.ne'⟩⟩

private lemma rest_summable : Summable fun d : ℕ => restWeight d / d := by
  have h := vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  have he (d : ℕ) : (d : ZMod 1) = 0 := Subsingleton.elim _ _
  simpa only [restWeight, vonMangoldt.residueClass, Set.indicator, Set.mem_ofPred_eq, he,
    ↓reduceIte] using h

def budget : ℝ := (∑' d : ℕ, restWeight d / d) + 1

lemma budget_nonneg : 0 ≤ budget :=
  add_nonneg (tsum_nonneg fun d => div_nonneg (restWeight_nonneg d) (Nat.cast_nonneg d)) zero_le_one

private lemma rest_limit :
    Tendsto (fun M : ℕ => (∑ d ∈ Ioc 0 M, restWeight d) / (M : ℝ)) atTop (𝓝 0) := by
  refine (Chebyshev.isLittleO_psi_sub_theta_id.tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).congr fun M => ?_
  simp only [Function.comp_apply, Pi.sub_apply, id_eq,
    Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, sum_filter]
  simp [restWeight]

lemma excess_mean {a b : ℕ} (hb : 0 < b) (hl : b ≤ a) (hc : a.Coprime b) :
    ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, excess (a*k+b)) ≤ budget*N := by
  have ha := hb.trans_le hl
  have ht := (rest_limit.comp (tendsto_step ha)).mul_const (a : ℝ)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with N hr hN
  have hr' : ∑ d ∈ Ioc 0 (a*N), restWeight d ≤ (N : ℝ) := by
    simp only [Function.comp_apply, Nat.cast_mul] at hr
    have hn : (0 : ℝ) < N := by positivity
    have hpos : (0 : ℝ) < a := by positivity
    field_simp at hr
    exact hr.le
  rw [sum_excess a b N hb hl]
  calc
    _ ≤ ∑ d ∈ Ioc 0 (a*N), (restWeight d / d * N + restWeight d) := by
      apply sum_le_sum
      intro d hd
      apply (mul_le_mul_of_nonneg_right (count_upper hc (mem_Ioc.mp hd).1 N)
        (restWeight_nonneg d)).trans
      exact le_of_eq (by ring)
    _ ≤ budget * N := by
      rw [sum_add_distrib, ← sum_mul, budget, add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (rest_summable.sum_le_tsum _
        (fun d _ => div_nonneg (restWeight_nonneg d) (Nat.cast_nonneg d))) (Nat.cast_nonneg _)) hr'

/-- The error at a prime multiple is localized on the multiples of that prime. -/
lemma Controlled.near_prime (H : Controlled g K D) {q : ℕ} (hq : q.Prime) (k : ℕ) :
    |A g (q*k+1) - A g k - g q| ≤ D + 3*K * excess (q*k+1) + 3*K * excess k +
      (if q ∣ k then 4*K*Real.log q else 0) := by
  have hK := H.nonneg
  have hq' := hq.pos
  have hd := H.step_nonneg
  have hp := H.size q hq'
  have h0 : 0 ≤ K * Real.log q := mul_nonneg hK (log_natCast_nonneg q)
  by_cases hk : k = 0
  · simp only [hk,mul_zero, zero_add, dvd_zero, ↓reduceIte]
    have h1 : A g 1 = 0 := by simp [A]
    have h2 : A g 0 = 0 := by simp [A]
    rw [h1,h2,sub_zero,zero_sub,abs_neg]
    linarith only [hp,hd,h0,mul_nonneg hK (excess_nonneg 1),mul_nonneg hK (excess_nonneg 0)]
  have hs := H.step (q*k) (by positivity)
  have hu := H.approx (q*k+1) (by positivity)
  have hv := H.approx (q*k) (by positivity)
  rw [A_prime_mul hq (Nat.pos_of_ne_zero hk), excess_prime_mul hq (Nat.pos_of_ne_zero hk)] at hv
  rw [abs_le] at hp hs hu hv ⊢
  split_ifs at hv ⊢ <;> constructor <;> linarith

private lemma sum_shift (u : Seq) (N : ℕ) :
    (∑ k ∈ range N, u k) + u N = ∑ k ∈ range N, u (k+1) + u 0 := by
  rw [← sum_range_succ, sum_range_succ']

lemma excess_initial : ∀ᶠ N : ℕ in atTop, (∑ k ∈ range N, excess k) ≤ budget*N := by
  filter_upwards [excess_mean (a := 1) (b := 1) one_pos le_rfl (by decide)] with N h
  have e := sum_shift excess N
  have hz : excess 0 = 0 := by simp [excess, A]
  simp only [one_mul] at h
  linarith only [h,e,hz,excess_nonneg N]

lemma prime_multiples {q : ℕ} (b : ℕ) (hq : q.Prime) {N : ℕ} (hn : q ≤ N) :
    (count 1 b N q : ℝ) * Real.log q ≤ 2 * N := by
  have hq' := hq.pos
  have hpos : (0 : ℝ) < q := by positivity
  apply le_trans (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg q)) (Nat.cast_nonneg _))
  apply le_trans (mul_le_mul_of_nonneg_right (count_upper (a := 1) (b := b) (by simp) hq.pos N)
    hpos.le)
  rw [add_mul, div_mul_cancel₀ _ hpos.ne', one_mul]
  linarith only [show (q : ℝ) ≤ N by exact_mod_cast hn]

def primeBudget (K D : ℝ) := D + 6*K*budget + 9*K

lemma Controlled.prime_progression (H : Controlled g K D) {q : ℕ} (hq : q.Prime) :
    ∀ᶠ N : ℕ in atTop, |(∑ k ∈ range N, A g (q*k+1)) -
      (∑ k ∈ range N, A g (1*k+1)) - N*g q| ≤ primeBudget K D * N := by
  have hK := H.nonneg
  filter_upwards [excess_mean (a := q) (b := 1) one_pos hq.one_lt.le (by simp),
    excess_initial, eventually_ge_atTop q] with N hu hv hn
  have h := (abs_sum_le_sum_abs (s := range N)
    (f := fun k => A g (q*k+1) - A g k - g q)).trans
    (sum_le_sum fun k _ => H.near_prime hq k)
  have he : (∑ k ∈ range N, if q ∣ k then 4*K*Real.log q else 0) =
      (count 1 0 N q : ℝ) * (4*K*Real.log q) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    simp [count]
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, he] at h
  have h0 : A g 0 = 0 := by simp [A]
  have sh := sum_shift (A g) N
  rw [h0, add_zero] at sh
  have hm := mul_le_mul_of_nonneg_left (prime_multiples 0 hq hn) hK
  have hz := (H.sum_size N).trans (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg N)) hK)
  simp only [one_mul]
  unfold primeBudget
  rw [abs_le] at hz h ⊢
  constructor <;> linarith only [h,hz,sh,hm,mul_le_mul_of_nonneg_left hu hK,
    mul_le_mul_of_nonneg_left hv hK]

end
end BoundedDifferences
