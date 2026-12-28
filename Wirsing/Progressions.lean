import Wirsing.Estimates

/-!
# The two comparisons of progressions

For a prime q, the contribution of primes greater than the length
of the progression can be read off from complementary factors < q.
For arbitrary m we choose two reduced progressions which exclude
the same primes, and use the estimate obtained in the first step.
-/

set_option autoImplicit false

namespace BoundedDifferences
open Filter Finset Real
open scoped Topology
noncomputable section

private def entry (q N p a : ℕ) : ℝ := if p ≤ q*N/a then hit q a p else 0
private def weight (q N p : ℕ) : ℝ := ∑ a ∈ Ioo 0 q, entry q N p a

private lemma weight_one {q N p a : ℕ} (ha : a ∈ Ioo 0 q) (h : a*p ≡ 1 [MOD q])
    (hle : a*p ≤ q*N) : weight q N p = 1 := by
  obtain ⟨ha0,ha'⟩ := mem_Ioo.mp ha
  unfold weight
  rw [sum_eq_single_of_mem a ha]
  · have hp : p ≤ q*N/a := (Nat.le_div_iff_mul_le ha0).mpr (by rwa [mul_comm])
    simp [entry, hp, hit, h]
  · intro b hb hne
    have hh : ¬ b*p ≡ 1 [MOD q] := fun h' =>
      hne (hit_unique (mem_Ioo.mp hb).2 ha' h' h)
    simp [entry, hit, hh]

private lemma witness {q N p : ℕ} (h : weight q N p ≠ 0) :
    ∃ a ∈ Ioo 0 q, a*p ≡ 1 [MOD q] ∧ a*p ≤ q*N := by
  obtain ⟨a,ha,he⟩ := exists_ne_zero_of_sum_ne_zero h
  have ha0 := (mem_Ioo.mp ha).1
  by_cases hp : p ≤ q*N/a
  · refine ⟨a,ha,?_,by rw [mul_comm]; exact (Nat.le_div_iff_mul_le ha0).mp hp⟩
    by_contra e
    simp [entry,hp,hit,e] at he
  · simp [entry,hp] at he

private lemma weight_bound (q N p : ℕ) : |weight q N p| ≤ 1 := by
  by_cases h : weight q N p = 0
  · simp [h]
  obtain ⟨a,ha,h,hle⟩ := witness h
  rw [weight_one ha h hle, abs_one]

private lemma weight_large {q N p : ℕ} (hq : q.Prime) (hp : p.Prime) (hn : q ≤ N)
    (hl : N < p) : weight q N p = count q 1 N p := by
  have hcop := (Nat.coprime_primes hq hp).mpr (hn.trans_lt hl).ne
  have hq0 := hq.pos
  have upper := (count_bounds hcop hp.pos 1 N).2
  rw [Nat.div_eq_of_lt hl,zero_add] at upper
  by_cases h : count q 1 N p = 0
  · rw [h, Nat.cast_zero]
    by_contra e
    obtain ⟨a,ha,hmod,hle⟩ := witness e
    have ha0 := (mem_Ioo.mp ha).1
    have hp0 := hp.pos
    obtain ⟨k,hk⟩ := (Nat.modEq_iff_exists_eq_add (show 1 ≤ a*p by
      exact Nat.succ_le_of_lt (by positivity))).mp hmod.symm
    have kn : k < N := by
      exact Nat.lt_of_mul_lt_mul_left (show q*k < q*N by omega)
    have hd : p ∣ q*k+1 := by rw [add_comm, ← hk]; exact dvd_mul_left p a
    have cl : 0 < count q 1 N p := card_pos.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr kn,hd⟩⟩
    omega
  · have one : count q 1 N p = 1 := by omega
    have pos : 0 < count q 1 N p := by omega
    obtain ⟨k,hk⟩ := card_pos.mp pos
    obtain ⟨hk,hd⟩ := mem_filter.mp hk
    obtain ⟨a,ha⟩ := hd
    have he : a*p = q*k+1 := by rw [mul_comm, ← ha]
    have ha0 : 0 < a := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at he)
    have hle : a*p ≤ q*N := by rw [he]; exact step_bound hq.one_lt.le hk
    have hal : a < q := by
      by_contra! ng
      exact (not_lt_of_ge hle) (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hl hq0)
        (Nat.mul_le_mul_right _ ng))
    rw [one, Nat.cast_one]
    apply weight_one (mem_Ioo.mpr ⟨ha0,hal⟩) _ hle
    rw [he, add_comm]
    exact ((Nat.modEq_iff_exists_eq_add (by omega : 1 ≤ 1 + q*k)).mpr ⟨k,rfl⟩).symm

private def total (q : ℕ) (g : Seq) (N : ℕ) : ℝ :=
  ∑ p ∈ (q*N).primesLE, weight q N p * g p

private lemma total_eq (q N : ℕ) (g : Seq) :
    total q g N =
      ∑ a ∈ Ioo 0 q, ∑ p ∈ (q*N/a).primesLE, hit q a p * g p := by
  simp only [total, weight, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  have eq : (q*N/a).primesLE = (q*N).primesLE.filter (fun p => p ≤ q*N/a) := by
    ext p
    simp only [Nat.mem_primesLE, mem_filter]
    exact ⟨fun h => ⟨⟨h.1.trans (Nat.div_le_self _ _), h.2⟩, h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  rw [eq, sum_filter]
  apply sum_congr rfl
  intro p _
  simp [entry, ite_mul]

variable {g h : Seq} {D K : ℝ}

private lemma total_mean {q : ℕ} (hq : q.Prime) (hh : ∀ p : ℕ, p.Prime → |h p| ≤ K)
    (he : ∀ p : ℕ, p.Prime → g p = h p * log p) :
    mean (fun N => total q g N / (N : ℝ)) = μ (V q * h) := by
  let part := fun a (N : ℕ) => (∑ p ∈ (q*N/a).primesLE, (hit q a * h) p * log p) / (N : ℝ)
  have eq : (fun N => total q g N / (N : ℝ)) = ∑ a ∈ Ioo 0 q, part a := by
    funext N
    rw [total_eq, sum_div, Finset.sum_apply]
    apply sum_congr rfl
    intro a _
    apply congrArg (· / (N : ℝ))
    apply sum_congr rfl
    intro p hp
    rw [he p (Nat.mem_primesLE.mp hp).2, Pi.mul_apply, mul_assoc]
  rw [eq, map_sum, μ_V_mul]
  apply sum_congr rfl
  intro a ha
  apply rational_cut (K := K) _ (mem_Ioo.mp ha).1 hq.pos
  intro p hp
  have hp' := hh p hp
  have kn := (abs_nonneg _).trans hp'
  simp only [Pi.mul_apply, hit]
  split <;> simp [hp',kn]

private lemma estimate_small (H : Controlled g K D) {q N : ℕ} (hq : q.Prime) (hn : q ≤ N) :
    |∑ p ∈ N.primesLE, (((count q 1 N p : ℝ) - count 1 1 N p) - weight q N p)*g p| ≤
      (2*K*log 4 + 2*K)*N := by
  have hK := H.nonneg
  have hqN := Nat.mem_primesLE.mpr ⟨hn,hq⟩
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ p ∈ N.primesLE, (2*K*log p + (if p = q then 2*K*N else 0)) := by
      apply sum_le_sum
      intro p hp
      have pp := (Nat.mem_primesLE.mp hp).2
      have sz := H.size p pp.pos
      have hw := weight_bound q N p
      rw [abs_mul]
      by_cases h : p = q
      · subst p
        have z : count q 1 N q = 0 := count_zero (by simp) (by
          simpa only [Nat.coprime_self] using hq.ne_one)
        rw [ite_eq_left rfl, z, Nat.cast_zero]
        have b : |0 - (count 1 1 N q : ℝ) - weight q N q| ≤ count 1 1 N q + (1 : ℝ) := by
          apply (abs_sub _ _).trans
          rw [zero_sub,abs_neg,Nat.abs_cast]
          exact add_le_add le_rfl hw
        apply (mul_le_mul b sz (abs_nonneg _) (by positivity)).trans
        nlinarith only [mul_le_mul_of_nonneg_left (prime_multiples 1 hq hn) hK,
          mul_nonneg hK (log_natCast_nonneg q)]
      · rw [ite_eq_right h, add_zero]
        have cp := (Nat.coprime_primes hq pp).mpr (Ne.symm h)
        have he : q.Coprime p ↔ Nat.Coprime 1 p := ⟨fun _ => Nat.coprime_one_left _,fun _ => cp⟩
        have e := count_diff (a := q) (b := 1) (b' := 1) (by simp) (by simp) he pp.pos N
        have b := (abs_sub _ _).trans (add_le_add e hw)
        exact (mul_le_mul b sz (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, sum_ite_eq' _ q, ite_eq_left hqN]
      linarith only [mul_le_mul_of_nonneg_left (theta_bound N) hK]

private lemma compare_prime (H : Controlled g K D) {q N : ℕ} (hq : q.Prime) (hn : q ≤ N) :
    |(∑ k ∈ range N, A g (q*k+1)) - (∑ k ∈ range N, A g (1*k+1)) - total q g N| ≤
      (2*K*log 4 + 2*K)*N := by
  have step : N ≤ q*N := Nat.le_mul_of_pos_left _ hq.pos
  rw [sum_A one_pos hq.one_lt.le (le_refl (q*N)), sum_A one_pos le_rfl (show 1*N ≤ q*N by
    simpa only [one_mul] using step), total, ← sum_sub_distrib, ← sum_sub_distrib]
  simp only [← sub_mul]
  apply le_trans _ (estimate_small H hq hn)
  apply le_of_eq
  apply congrArg abs
  symm
  apply sum_subset (Nat.primesLE_mono step)
  intro p hp he
  have pp := (Nat.mem_primesLE.mp hp).2
  have hl : N < p := lt_of_not_ge fun h => he (Nat.mem_primesLE.mpr ⟨h,pp⟩)
  have hz : count 1 1 N p = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro k hk
    obtain ⟨hk,hd⟩ := mem_filter.mp hk
    have := Nat.le_of_dvd (by positivity : 0 < 1*k+1) hd
    simp only [one_mul] at this
    rw [mem_range] at hk
    omega
  rw [weight_large hq pp hn hl, hz, Nat.cast_zero,sub_zero, sub_self, zero_mul]

lemma Controlled.approx_V (H : Controlled g K D) (hh : ∀ p : ℕ, p.Prime → |h p| ≤ K)
    (he : ∀ p : ℕ, p.Prime → g p = h p * log p) (q : ℕ) (hq : q.Prime) :
    |g q - μ (V q * h)| ≤ primeBudget K D + (2*K*log 4 + 2*K) := by
  rw [← total_mean hq hh he, ← mean_const (g q), ← map_sub]
  apply mean_abs_le
  filter_upwards [H.prime_progression hq, eventually_ge_atTop q] with N h₁ hn
  have h₂ := compare_prime H hq hn
  have hp : (0 : ℝ) < N := by exact_mod_cast hq.pos.trans_le hn
  rw [Pi.sub_apply, ← mul_div_cancel_right₀ (g q) hp.ne', ← sub_div, abs_div,
    Nat.abs_cast, div_le_iff₀ hp]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith

private lemma compare_reduced {a b c d N M : ℕ} (hb : 0 < b) (hb' : b ≤ a)
    (hc : a.Coprime b) (hd : 0 < d) (hd' : d ≤ c) (hc' : c.Coprime d)
    (he : ∀ p, a.Coprime p ↔ c.Coprime p) (hM : a*N ≤ M) (hM' : c*N ≤ M) (g : Seq) :
    |(∑ k ∈ range N, A g (a*k+b)) - (∑ k ∈ range N, A g (c*k+d))| ≤
      ∑ p ∈ M.primesLE, |g p| := by
  rw [sum_A hb hb' hM, sum_A hd hd' hM', ← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro p hp
  rw [← sub_mul,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (count_diff hc hc' (he p)
    (Nat.mem_primesLE.mp hp).2.pos N)

private lemma subtract_step (H : Controlled g K D) {m : ℕ} (hm : 0 < m) (k : ℕ) :
    |g m - (A g ((m*m)*k+(m+1)) - A g (m*k+1))| ≤
      D + 3*K*excess ((m*m)*k+(m+1)) + 3*K*excess (m*k+1) := by
  have eq : m*(m*k+1)+1 = m*m*k+(m+1) := by ring
  have s := H.step (m*(m*k+1)) (by positivity)
  rw [eq, H.add m hm _ (by positivity) (by simp)] at s
  have e := H.approx (m*m*k+(m+1)) (by positivity)
  have e' := H.approx (m*k+1) (by positivity)
  rw [abs_le] at s e e' ⊢
  constructor <;> linarith

lemma Controlled.uniform (H : Controlled g K D) (hh : ∀ p : ℕ, p.Prime → |h p| ≤ K)
    (he : ∀ p : ℕ, p.Prime → g p = h p * log p) (hmean : μ h = 0) {m : ℕ} (hm : 1 < m) :
    |g m| ≤ D + 6*K*budget + (K*K+1) := by
  have mpos : 0 < m := by omega
  have m1 : m+1 ≤ m*m := by nlinarith
  have mc : (m*m).Coprime (m+1) := by simp [Nat.coprime_mul_iff_left]
  have mc' : m.Coprime 1 := by simp
  have ce (p : ℕ) : (m*m).Coprime p ↔ m.Coprime p := by simp [Nat.coprime_mul_iff_left]
  have em := excess_mean (by omega : 0 < m+1) m1 mc
  have em' := excess_mean one_pos hm.le mc'
  have ps := primes_estimate hh hmean (H.approx_V hh he) (Nat.mul_pos mpos mpos)
  obtain ⟨N,⟨h₁,h₂,h₃,h₄⟩⟩ := (em.and (em'.and (ps.and (eventually_gt_atTop 0)))).exists
  have hl : m*N ≤ m*m*N := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ mpos)
  have comp := (compare_reduced (by omega) m1 mc one_pos hm.le mc' ce (le_refl _) hl g).trans h₃
  have bound := (abs_sum_le_sum_abs
    (fun k => g m - (A g (m*m*k+(m+1)) - A g (m*k+1))) (range N)).trans
      (sum_le_sum fun k _ => subtract_step H mpos k)
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum] at bound
  have hpos : (0 : ℝ) < N := by exact_mod_cast h₄
  have hK := H.nonneg
  apply le_of_mul_le_mul_left _ hpos
  rw [← abs_of_pos hpos, ← abs_mul, abs_of_pos hpos]
  rw [abs_le] at bound comp ⊢
  constructor <;> linarith only [bound,comp,mul_le_mul_of_nonneg_left h₁ hK,
    mul_le_mul_of_nonneg_left h₂ hK]

end
end BoundedDifferences
