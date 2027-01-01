import Falconer.RenOSWGridProjection
import Falconer.RenOSWProductInverse
import Falconer.RenOSWWeightedCauchy

namespace Falconer
noncomputable section
open Set Finset Filter Metric
open scoped BigOperators
open Classical
set_option maxHeartbeats 2000000

/-- Pointwise count of actual grid projections whose original pair
collides at width 2δ, with explicit clipping of small differences. -/
theorem renOSW_grid_pair_bound (M n : ℕ) (hM : 0<M)
    (z : Fin (n+1)→ℝ) {δ : ℝ} (hδ : 0<δ)
    (hMδ : (M:ℝ)*δ=1) :
    (∑ a:Fin (n+1)→Fin M,
      if |∑ i,renOSW_grid M (a i)*z i|≤2*δ then (1:ℝ) else 0) ≤
      (M:ℝ)^(n+1)*(8*δ/(max δ (renOSW_maxDiff n z))+5*δ) := by
  have hMR : 0<(M:ℝ) := by exact_mod_cast hM
  let D := renOSW_maxDiff n z
  by_cases hD : D≤δ
  · rw [max_eq_left hD,show 8*δ/δ=8 by field_simp]
    calc
      _ ≤ ∑ _a:Fin (n+1)→Fin M,(1:ℝ) := Finset.sum_le_sum
        (fun a _=>by split <;> norm_num)
      _ = (M:ℝ)^(n+1) := by simp [Fintype.card_fun]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (by linarith)
  · have hDpos : 0<D := hδ.trans (lt_of_not_ge hD)
    rw [max_eq_right (le_of_not_ge hD)]
    obtain ⟨i,hi⟩ := renOSW_maxDiff_attained n z
    have hzi : z i≠0 := by
      intro h
      change D=|z i| at hi
      rw [h,abs_zero] at hi
      linarith
    calc
      _ ≤ (M:ℝ)^n*(8*(M:ℝ)*δ/|z i|+5) := renOSW_grid_projection_count M n hM z i hδ.le hzi
      _ = _ := by
        change D=|z i| at hi
        rw [←hi,pow_succ]
        calc
          _ = (M:ℝ)^n*((M:ℝ)*(8*δ/D+5*δ)) := by
            congr 1
            rw [mul_add,mul_div_assoc,show (M:ℝ)*(5*δ)=5 by rw [show (M:ℝ)*(5*δ)=5*((M:ℝ)*δ) by ring,hMδ,mul_one]]
            ring
          _ = _ := by ring

/-- Projection of the original finite tuple, no additional sample. -/
def renOSW_projection {ι : Type*} (M n : ℕ) (x : ι→ℝ)
    (a : Fin (n+1)→Fin M) (f : Fin (n+1)→ι) : ℝ :=
  ∑ i,renOSW_grid M (a i)*x (f i)

/-- Finite average of original weighted projected collision masses over
the actual coefficient product grid. The high-dimensional quadratic
cap produces a uniform O(δ) expected collision mass. -/
theorem renOSW_projection_average {ι : Type*} [Fintype ι]
    (w x : ι→ℝ) (M n N : ℕ) {κ C : ℝ}
    (hM : 0<M) (hMδ : (M:ℝ)*renDepthRadius N=1)
    (hκ : 0<κ) (hC : 0≤C) (hn : 2≤((n+1:ℕ):ℝ)*κ)
    (hw : ∀ i,0≤w i) (ht : ∑ i,w i=1)
    (hball : ∀ c r, renDepthRadius N≤r → r≤1 →
      (∑ j,if |x j-c|≤r then w j else 0)≤C*r^κ) :
    ∑ a:Fin (n+1)→Fin M,
      renOSW_collision (renFiniteSumWeight w (n+1)) (renOSW_projection M n x a) (renDepthRadius N) ≤
      (M:ℝ)^(n+1)*(renDepthRadius N*(8*(1+4*C^(n+1))+5)) := by
  let δ := renDepthRadius N
  have hδ : 0<δ := renDepthRadius_pos N
  let W := renFiniteSumWeight w (n+1)
  let D (f g:Fin (n+1)→ι) := max δ (renOSW_maxDiff n (fun i=>x (f i)-x (g i)))
  have hW (f:Fin (n+1)→ι) : 0≤W f := renFiniteSumWeight_nonneg w hw _ _
  have hWt : ∑ f,W f=1 := renFiniteSumWeight_total w ht _
  have hrow (f:Fin (n+1)→ι) : ∑ g,W g/D f g≤1+4*C^(n+1) :=
    renOSW_product_inverse_energy w x n N hκ hC hn hw ht hball f
  have he (a:Fin (n+1)→Fin M) (f g:Fin (n+1)→ι) :
      renOSW_projection M n x a f-renOSW_projection M n x a g =
      ∑ i,renOSW_grid M (a i)*(x (f i)-x (g i)) := by
    unfold renOSW_projection
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change (∑ a,renOSW_collision W (renOSW_projection M n x a) δ)≤_
  unfold renOSW_collision
  simp_rw [he]
  rw [Finset.sum_comm]
  have H (f g:Fin (n+1)→ι) :
      (∑ a:Fin (n+1)→Fin M,
        if |∑ i,renOSW_grid M (a i)*(x (f i)-x (g i))|≤2*δ then W f*W g else 0) ≤
      W f*W g*((M:ℝ)^(n+1)*(8*δ/D f g+5*δ)) := by
    have he' (a:Fin (n+1)→Fin M) :
        (if |∑ i,renOSW_grid M (a i)*(x (f i)-x (g i))|≤2*δ then W f*W g else 0) =
        W f*W g*(if |∑ i,renOSW_grid M (a i)*(x (f i)-x (g i))|≤2*δ then (1:ℝ) else 0) := by
      split <;> simp_all
    simp_rw [he',←Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (renOSW_grid_pair_bound M n hM _ hδ hMδ)
      (mul_nonneg (hW f) (hW g))
  calc
    _ = ∑ f:Fin (n+1)→ι,∑ g:Fin (n+1)→ι,∑ a:Fin (n+1)→Fin M,
          if |∑ i,renOSW_grid M (a i)*(x (f i)-x (g i))|≤2*δ then W f*W g else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      exact Finset.sum_comm
    _ ≤ ∑ f:Fin (n+1)→ι,∑ g:Fin (n+1)→ι,W f*W g*((M:ℝ)^(n+1)*(8*δ/D f g+5*δ)) :=
      Finset.sum_le_sum (fun f _=>Finset.sum_le_sum (fun g _=>H f g))
    _ = (M:ℝ)^(n+1)*δ*∑ f,W f*(8*(∑ g,W g/D f g)+5) := by
      calc
        _ = ∑ f:Fin (n+1)→ι,∑ g:Fin (n+1)→ι,
            (M:ℝ)^(n+1)*δ*(W f*(8*(W g/D f g)+5*W g)) := by
          apply Finset.sum_congr rfl
          intro f _
          apply Finset.sum_congr rfl
          intro g _
          ring
        _ = (M:ℝ)^(n+1)*δ*∑ f,W f*(8*(∑ g,W g/D f g)+5) := by
          simp_rw [←Finset.mul_sum]
          congr 1
          apply Finset.sum_congr rfl
          intro f _
          rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,hWt,mul_one]
    _ ≤ (M:ℝ)^(n+1)*δ*(∑ f:Fin (n+1)→ι,W f*(8*(1+4*C^(n+1))+5)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro f _
      apply mul_le_mul_of_nonneg_left _ (hW f)
      linarith [hrow f]
    _ = _ := by rw [←Finset.sum_mul,hWt,one_mul]; ring

/-- Select a real grid coefficient vector whose genuine collision
mass is at most the finite average. -/
theorem renOSW_projection_select {ι : Type*} [Fintype ι]
    (w x : ι→ℝ) (M n N : ℕ) {κ C : ℝ}
    (hM : 0<M) (hMδ : (M:ℝ)*renDepthRadius N=1)
    (hκ : 0<κ) (hC : 0≤C) (hn : 2≤((n+1:ℕ):ℝ)*κ)
    (hw : ∀ i,0≤w i) (ht : ∑ i,w i=1)
    (hball : ∀ c r, renDepthRadius N≤r → r≤1 →
      (∑ j,if |x j-c|≤r then w j else 0)≤C*r^κ) :
    ∃ a:Fin (n+1)→Fin M,
      renOSW_collision (renFiniteSumWeight w (n+1)) (renOSW_projection M n x a) (renDepthRadius N)≤
      renDepthRadius N*(8*(1+4*C^(n+1))+5) := by
  have H := renOSW_projection_average w x M n N hM hMδ hκ hC hn hw ht hball
  by_contra! hfail
  let E := fun a:Fin (n+1)→Fin M=>renOSW_collision (renFiniteSumWeight w (n+1))
    (renOSW_projection M n x a) (renDepthRadius N)
  have hnon : (Finset.univ : Finset (Fin (n+1)→Fin M)).Nonempty :=
    ⟨fun _=>⟨0,hM⟩,Finset.mem_univ _⟩
  have hlt : ∑ _a:Fin (n+1)→Fin M,renDepthRadius N*(8*(1+4*C^(n+1))+5) <
      ∑ a,E a := Finset.sum_lt_sum_of_nonempty hnon (fun a _=>hfail a)
  have hc : (∑ _a:Fin (n+1)→Fin M,renDepthRadius N*(8*(1+4*C^(n+1))+5))=
      (M:ℝ)^(n+1)*(renDepthRadius N*(8*(1+4*C^(n+1))+5)) := by simp [Fintype.card_fun,nsmul_eq_mul]
  rw [hc] at hlt
  exact (not_lt_of_ge H) hlt

/-- Fully finite high-dimensional Marstrand theorem for the real
product law under the original weak Frostman cap. Uniform constants,
genuine coefficients in [1/2,1], original tuple image, and actual
h-separated sample of cardinal at least l/h. -/
theorem renOSW_finite_marstrand {κ C : ℝ} (hκ : 0<κ) (hC : 0≤C) :
    ∃ m:ℕ, 0 < m ∧ ∃ l:ℝ, 0<l ∧
    ∀ {ι : Type*} [Fintype ι] (w x:ι→ℝ) (h:ℝ),0<h → h≤1 →
      (∀ i,0≤w i) → (∑ i,w i)=1 →
      (∀ c r,h≤r → r≤1 → (∑ j,if |x j-c|≤r then w j else 0)≤C*r^κ) →
      ∃ v:Fin m→ℝ, (∀ i,v i∈Icc (1/2:ℝ) 1) ∧
      ∃ T:Finset ℝ, (T:Set ℝ)⊆Set.range (fun f:Fin m→ι=>∑ i,v i*x (f i)) ∧
        (∀ y∈T,∀ z∈T,y≠z→h < |y-z|) ∧ l/h≤(T.card:ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_ge (2/κ)
  have hn' : 2≤((n+1:ℕ):ℝ)*κ := by
    have H := (div_le_iff₀ hκ).mp hn
    push_cast
    nlinarith
  let A := 8*(1+4*C^(n+1))+5
  have hA : 0<A := by unfold A; positivity
  refine ⟨n+1,by omega,1/(2*A),by positivity,?_⟩
  intro ι _ w x h hh hh1 hw ht hball
  obtain ⟨N,hN,hN'⟩ := renOSW_dyadic_above hh hh1
  let δ := renDepthRadius N
  let M := 2^N
  have hδ : 0<δ := renDepthRadius_pos N
  have hM : 0<M := by unfold M; positivity
  have hMδ : (M:ℝ)*δ=1 := by
    unfold M δ renDepthRadius
    push_cast
    rw [←mul_pow]
    norm_num
  obtain ⟨a,ha⟩ := renOSW_projection_select w x M n N hM hMδ hκ hC hn' hw ht
    (fun c r hr hr1=>hball c r (hN.trans hr) hr1)
  let v (i:Fin (n+1)) := renOSW_grid M (a i)
  obtain ⟨T,hT,hsep,hcard⟩ := renOSW_weighted_projected_net
    (renFiniteSumWeight w (n+1)) (renOSW_projection M n x a) hδ.le
    (show 0<δ*A by positivity) (renFiniteSumWeight_nonneg w hw _) (renFiniteSumWeight_total w ht _) ha
  refine ⟨v,fun i=>renOSW_grid_mem M (a i),T,hT,?_,?_⟩
  · exact fun y hy z hz hne=>hN.trans_lt (hsep y hy z hz hne)
  · calc
      _ = 1/((2*h)*A) := by ring
      _ ≤ 1/(δ*A) := div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (mul_le_mul_of_nonneg_right hN'.le hA.le)
      _ ≤ _ := hcard

end
end Falconer
