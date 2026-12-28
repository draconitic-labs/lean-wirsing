/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Modified file. The theorem statement is adapted from the Formal Conjectures
project. The Lean proof and auxiliary files were developed independently.
-/
import Wirsing.Progressions

/-!
# Erdős problem 491

Wirsing's theorem on additive functions with bounded differences.
The statement is adapted from the Formal Conjectures project,
ErdosProblems/491.lean, commit d3dbc6f0a6e87ee69238d653b045db30ca5a6c63.
-/

set_option autoImplicit false

namespace BoundedDifferences
open Filter Real
noncomputable section

private lemma nearby {f : Seq} {C : ℝ} (step : ∀ n : ℕ, |f (n+1)-f n| < C)
    (m k : ℕ) : |f (m+k) - f m| ≤ k*C := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.cast_succ,add_mul,one_mul,add_comm ((k : ℝ)*C)]
    exact (abs_sub_le _ (f (m+k)) _).trans (add_le_add (step _).le ih)

lemma logarithmic_growth {f : Seq} (hf : AdditiveOnCoprime f) {C : ℝ}
    (step : ∀ n : ℕ, |f (n+1)-f n| < C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n → |f n| ≤ K * log n := by
  have hc := (abs_nonneg _).trans_lt (step 0)
  have hl := log_pos (by norm_num : (1 : ℝ) < 2)
  let K := (3*C + |f 2|) / log 2
  have hK : 0 ≤ K := by unfold K; positivity
  have he : K * log 2 = 3*C + |f 2| := div_mul_cancel₀ _ hl.ne'
  refine ⟨K,hK,?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hn' : n = 1
    · simp [hn',hf.one]
    let k := 2*((n-2)/4)+1
    have hpos : 0 < k := by unfold k; omega
    have ha : 2*k ≤ n := by unfold k; omega
    have hb : n - 2*k ≤ 3 := by unfold k; omega
    have hcop : Nat.Coprime 2 k := by
      unfold k
      simp
    have hclose := nearby step (2*k) (n-2*k)
    rw [Nat.add_sub_of_le ha] at hclose
    have hb' : |f n - f (2*k)| ≤ 3*C := hclose.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) hc.le)
    have hl' := log_le_log (by positivity : (0 : ℝ) < 2*k) (show (2 : ℝ)*k ≤ n by
      exact_mod_cast ha)
    rw [log_mul (by norm_num) (by positivity)] at hl'
    calc
      _ ≤ |f n - f (2*k)| + |f (2*k)| := by
        linarith only [abs_sub_abs_le_abs_sub (f n) (f (2*k))]
      _ ≤ 3*C + (|f 2| + |f k|) := by
        apply add_le_add hb'
        rw [hf 2 (by decide) k hpos hcop]
        exact abs_add_le _ _
      _ ≤ K * log n := by
        linarith only [ih k (by omega) hpos,he,mul_le_mul_of_nonneg_left hl' hK]

private lemma log_step (n : ℕ) (hn : 0 < n) :
    |log (↑(n+1 : ℕ) : ℝ) - log n| ≤ log 2 := by
  have hpos : (0 : ℝ) < n := by positivity
  have h : (↑(n+1 : ℕ) : ℝ) ≤ 2 * n := by exact_mod_cast (show n+1 ≤ 2*n by omega)
  have hl := log_le_log (by positivity) h
  rw [log_mul (by norm_num) hpos.ne'] at hl
  have hu := log_le_log hpos (show (n : ℝ) ≤ ↑(n+1 : ℕ) by exact_mod_cast n.le_succ)
  rw [abs_of_nonneg (sub_nonneg.mpr hu)]
  linarith only [hl]

lemma subtract_log {f : Seq} (hf : AdditiveOnCoprime f) {C K : ℝ}
    (step : ∀ n : ℕ, |f (n+1)-f n| < C) (hk : 0 ≤ K)
    (bound : ∀ n : ℕ, 0 < n → |f n| ≤ K * log n) (c : ℝ) :
    Controlled (fun n => f n - c*log n) (K+|c|) (C+|c| * log 2) where
  add a ha b hb h := by
    simp only [hf a ha b hb h, Nat.cast_mul, log_mul (by positivity : (a : ℝ) ≠ 0)
      (by positivity : (b : ℝ) ≠ 0)]
    ring
  step k hk' := by
    rw [sub_sub_sub_comm, ← mul_sub]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add (step k).le (mul_le_mul_of_nonneg_left (log_step k hk') (abs_nonneg c))
  size k hk' := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_nonneg (log_natCast_nonneg k), add_mul]
    exact add_le_add (bound k hk') le_rfl
  nonneg := add_nonneg hk (abs_nonneg _)
  step_nonneg := by
    have hc := (abs_nonneg _).trans_lt (step 0)
    positivity

end
end BoundedDifferences

namespace Erdos491
open BoundedDifferences Filter

/-- A positive answer to Erdős problem 491, due to E. Wirsing (1970). -/
theorem erdos_491 :
    ∀ (f : ℕ → ℝ), (∀ a > 0, ∀ b > 0, a.Coprime b → f (a * b) = f a + f b) →
      (∃ C : ℝ, ∀ n : ℕ, |f (n + 1) - f n| < C) →
      ∃ c : ℝ, (fun n : ℕ ↦ f n - c * Real.log n) =O[atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
  intro f hf hc
  obtain ⟨C,hC⟩ := hc
  obtain ⟨K,hK,hfK⟩ := logarithmic_growth hf hC
  let u : Seq := fun p => f p / Real.log p
  let c := μ u
  let g : Seq := fun n => f n - c*Real.log n
  let h : Seq := u - fun _ => c
  have H : Controlled g (K+|c|) (C+|c| * Real.log 2) := subtract_log hf hC hK hfK c
  have hmean : μ h = 0 := by rw [show h = u - fun _ => c from rfl, map_sub, μ_const, sub_eq_zero]
  have he (p : ℕ) (hp : p.Prime) : g p = h p * Real.log p := by
    have hl := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt : (1 : ℝ) < p)
    simp only [g,h,u,Pi.sub_apply,sub_mul,div_mul_cancel₀ _ hl.ne']
  have hh (p : ℕ) (hp : p.Prime) : |h p| ≤ K+|c| := by
    have hl := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt : (1 : ℝ) < p)
    have e := H.size p hp.pos
    rw [he p hp, abs_mul, abs_of_pos hl] at e
    exact le_of_mul_le_mul_right e hl
  refine ⟨c,Asymptotics.IsBigO.of_bound
    (C+|c| * Real.log 2 + 6*(K+|c|)*budget + ((K+|c|)*(K+|c|)+1)) ?_⟩
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [Real.norm_eq_abs, norm_one, mul_one]
  exact H.uniform hh he hmean hn

#print axioms erdos_491

end Erdos491
