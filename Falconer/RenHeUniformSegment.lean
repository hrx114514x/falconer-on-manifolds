import Falconer.RenHeSegmentScale
import Falconer.RenLiFromHe

namespace Falconer
noncomputable section
open Set Finset Filter
open scoped BigOperators Pointwise Topology
open Classical

/-- Uniform exponent selection: for α in [0,C], there is a bounded
positive integer m with uniform M/m strictly inside the exponent
interval [α+β/4, α+β/2]. -/
theorem renHe_uniform_exponent_select {C β : ℝ} (hC : 0≤C) (hβ : 0<β) :
    ∃ M:ℝ, 1≤M ∧ ∃ N:ℕ, ∀ α∈Icc (0:ℝ) C, ∃ m:ℕ, 0 < m ∧ m≤N ∧
      α+β/4 ≤ M/(m:ℝ) ∧ M/(m:ℝ)≤α+β/2 := by
  let M := 4*(C+β+1)^2/β+1
  have hM : 1≤M := by dsimp [M]; linarith [div_nonneg (show 0≤4*(C+β+1)^2 by positivity) hβ.le]
  have hMp : 0<M := by linarith
  let N := ⌈2*M/β⌉₊
  refine ⟨M,hM,N,?_⟩
  intro α ha
  let a := α+β/2
  have ha0 : 0<a := by dsimp [a]; linarith [ha.1]
  have haβ : β/2≤a := by dsimp [a]; linarith [ha.1]
  have haC : a≤C+β+1 := by dsimp [a]; linarith [ha.2]
  let m := ⌈M/a⌉₊
  have hm : M/a≤(m:ℝ) := Nat.le_ceil _
  have hmpReal : 0<(m:ℝ) := (div_pos hMp ha0).trans_le hm
  have hmp : 0 < m := by exact_mod_cast hmpReal
  have hm' : (m:ℝ)≤M/a+1 := (Nat.ceil_lt_add_one (div_nonneg hMp.le ha0.le)).le
  have hmN : m≤N := by
    unfold m N
    apply Nat.ceil_mono
    calc
      M/a ≤ M/(β/2) := div_le_div_of_nonneg_left hMp.le (by positivity) haβ
      _ = _ := by ring
  have hma : M≤(m:ℝ)*a := (div_le_iff₀ ha0).mp hm
  have hMβ : 4*a^2≤M*β := by
    have hp := pow_le_pow_left₀ ha0.le haC 2
    unfold M
    field_simp [hβ.ne']
    nlinarith
  have hdiff : 0≤a-β/4 := by linarith
  have hround : (m:ℝ)*(a-β/4)≤M := by
    calc
      _ ≤ (M/a+1)*(a-β/4) := mul_le_mul_of_nonneg_right hm' hdiff
      _ ≤ M := by
        apply (mul_le_mul_right ha0).mp
        calc
          _ = M*a+a^2-M*β/4-a*β/4 := by field_simp [ha0.ne'] <;> ring
          _ ≤ M*a+a^2-a^2-a*β/4 := by
            have hA : a^2≤M*β/4 := (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr (by simpa [mul_comm] using hMβ)
            exact sub_le_sub_right (sub_le_sub_left hA _) _
          _ = M*a-a*β/4 := by ring
          _ ≤ _ := sub_le_self _ (by positivity)
  refine ⟨m,hmp,hmN,?_,?_⟩
  · apply (le_div_iff₀ hmpReal).mpr
    convert hround using 1
    dsimp [a]
    ring
  · exact (div_le_iff₀ hmpReal).mpr (by dsimp [a] at hma; linarith)

/-- Real Bourgain–Gamburd small-segment uniformization. The original
segment length exponent can vary over a bounded interval; one bounded
number of products gives a uniform exponent M≥1 and precision β/8. -/
theorem renHe_uniform_segment {C β : ℝ} (hC : 0≤C) (hβ : 0<β) :
    ∃ M≥1, ∃ N:ℕ, ∃ δ₀>0, ∀ (S:Set ℝ) (j:ℕ) (δ:ℝ),
      0<δ → δ≤δ₀ → (∃ α∈Icc (0:ℝ) C, renHeSegment S j δ α β) →
      renHeSegment S (j+N) δ M (β/8) := by
  obtain ⟨M,hM,N,hsel⟩ := renHe_uniform_exponent_select hC hβ
  obtain ⟨d₁,hd₁,b₁⟩ := renLi_small_const_power (show 0<β/4 by positivity) 2
  obtain ⟨d₂,hd₂,b₂⟩ := renLi_small_const_power (show 0<β/8 by positivity) ((3:ℝ)^N)
  refine ⟨M,hM,N,min (min d₁ d₂) 1,lt_min (lt_min hd₁ hd₂) (by norm_num),?_⟩
  intro S j δ hδ hδd hseg
  have hδ₁ : δ≤d₁ := (hδd.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hδ₂ : δ≤d₂ := (hδd.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hδ1 : δ≤1 := hδd.trans (min_le_right _ _)
  obtain ⟨α,hα,hαseg⟩ := hseg
  obtain ⟨m,hm,hmN,hlow,hup⟩ := hsel α hα
  let ℓ := M/(m:ℝ)
  have hmR : 0<(m:ℝ) := by exact_mod_cast hm
  have hℓ : (m:ℝ)*ℓ=M := by dsimp [ℓ]; field_simp
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  have hfit : 2*δ^ℓ≤δ^α := by
    have hh := mul_le_mul_of_nonneg_right (b₁ δ hδ hδ₁) (Real.rpow_nonneg hδ.le ℓ)
    rw [←Real.rpow_add hδ] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith))
  have H := renHe_segment_rescale S j n hδ hδ1
    (show α≤ℓ by linarith) (show ℓ≤α+β by linarith)
    hfit hαseg
  intro x hx
  rw [Nat.succ_eq_add_one] at hℓ hmN
  obtain ⟨a,ha,he⟩ := H x (by rwa [hℓ])
  refine ⟨a,renScalarGenerated_mono_stage S (by omega) ha,?_⟩
  rw [hℓ] at he
  have hpow : (3:ℝ)^n ≤ (3:ℝ)^N := pow_le_pow_right₀ (by norm_num) (by omega)
  have hbound : (3:ℝ)^n*δ^(M+(α+β-ℓ)) ≤ δ^(M+β/8) := by
    calc
      _ ≤ (3:ℝ)^N*δ^(M+β/2) := by
        apply mul_le_mul hpow
        · apply Real.rpow_le_rpow_of_exponent_ge hδ hδ1
          linarith
        · positivity
        · positivity
      _ ≤ δ^(-(β/8))*δ^(M+β/2) :=
        mul_le_mul_of_nonneg_right (b₂ δ hδ hδ₂) (by positivity)
      _ = δ^(M+3*β/8) := by rw [←Real.rpow_add hδ]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hδ hδ1 (by linarith)
  exact he.trans hbound

end
end Falconer
