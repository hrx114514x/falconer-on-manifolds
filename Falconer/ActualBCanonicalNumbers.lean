import Falconer.ActualBScaleBudget

open Set
namespace Falconer
noncomputable section

/-- The actual physical center losses of B are absorbed by the same
τ and cap scales, on both radial and angular rejection branches. -/
theorem bCanonical_rejection_geometry {Z P A B M c K W L : ℝ}
    (hZ : 1≤Z) (hP : 0<P) (hA : 0<A) (hB : 0≤B) (hM : 0≤M)
    (hc : 0<c) (hK : 0≤K) (hL : 0≤L)
    (hpay : 16*M*B*(K+1)≤Z^20)
    (hW : (3*B)*(1+rejectionSymbolBudget Z L+(rejectionCapRadius Z (P/A) c)⁻¹+(P/A)/Z^30)≤W) :
    let τ := Z^30/P
    let s := B/P
    let D := B/A
    let δ := rejectionCapRadius Z (P/A) c
    M*(4*s+D*δ+D*δ)≤τ/2 ∧
    M*(2*s+D*δ)≤τ/(2*(K+1)) ∧
    2*s+D≤W*τ := by
  dsimp only
  let τ := Z^30/P
  let δ := rejectionCapRadius Z (P/A) c
  have hz : 0<Z := by linarith
  have hδ : 0<δ := rejectionCapRadius_pos hz (div_pos hP hA) hc
  have hτ : 0<τ := by dsimp [τ]; positivity
  have hK₁ : 1≤K+1 := by linarith
  have HH := rejectionDrift_half_threshold (Z:=Z) (P:=P) (A:=A) (c:=c)
    (C:=4*M*B*(K+1)) hZ hP hA (by positivity) (by linarith)
  refine ⟨?_,?_,?_⟩
  · refine (show M*(4*(B/P)+B/A*δ+B/A*δ)≤
      (4*M*B*(K+1))*(P⁻¹+A⁻¹*δ) by
        have h₁ : 0≤M*(B/A)*δ := by positivity
        have h₂ : 0≤M*(B/P) := by positivity
        have h₃ : 0≤K*M*(B/P) := by positivity
        have h₄ : 0≤K*M*(B/A)*δ := by positivity
        simp only [div_eq_mul_inv] at *
        nlinarith).trans HH
  · apply (le_div_iff₀ (by positivity : 0<2*(K+1))).mpr
    refine (show M*(2*(B/P)+B/A*δ)*(2*(K+1))≤
      (4*M*B*(K+1))*(P⁻¹+A⁻¹*δ) by
        have h : 0≤2*M*(B/A)*δ*(K+1) := by positivity
        simp only [div_eq_mul_inv] at *
        nlinarith).trans (by linarith [HH])
  · apply (div_le_iff₀ hτ).mp
    have Hratio : (2*(B/P)+B/A)/τ = B*(2/Z^30+(P/A)/Z^30) := by
      dsimp [τ]
      field_simp
      ring
    rw [Hratio]
    let W₀ := 1+rejectionSymbolBudget Z L+δ⁻¹+(P/A)/Z^30
    have hDom := rejectionJointCost_dominates (X:=1) hZ (div_pos hP hA) hc hL
    change 1≤W₀ ∧ rejectionSymbolBudget Z L≤W₀ ∧ δ⁻¹≤W₀ ∧ P/A/Z^30≤W₀ at hDom
    have h₂ : 2/Z^30≤2*W₀ := by
      have hZ₃ : 1≤Z^30 := one_le_pow₀ hZ
      have hh : 2/Z^30≤2 := (div_le_iff₀ (by positivity : 0<Z^30)).mpr (by nlinarith)
      exact hh.trans (by linarith [hDom.1])
    exact (show B*(2/Z^30+P/A/Z^30)≤(3*B)*W₀ by
      have := hDom.2.2.2
      nlinarith [mul_nonneg hB (sub_nonneg.mpr h₂),mul_nonneg hB (sub_nonneg.mpr this)]).trans hW

/-- The original next-level test width dominates the actual two
retained constraints and the actual cap-center drift. -/
theorem bCanonical_retained_width {Z P A G B M c J i : ℝ}
    (hZ : 1≤Z) (hP : 0<P) (hA : 0<A) (hG : A≤G)
    (hB : 0≤B) (hM : 0≤M) (hc : 0<c) (hJ : 0<J) (hi : i≤J)
    (hpay : 2+M*B≤Z^470) :
    2*(Z^30/P)+M*(B/G)*rejectionCapRadius Z (P/A) c≤
      (2-i/J)*(Z^500/P) := by
  have hp : 0<G := hA.trans_le hG
  have hZp : 0<Z := by linarith
  have hD := rejectionCapRadius_mul_le (Z:=Z) (c:=c) (div_pos hP hA)
  have hδ : rejectionCapRadius Z (P/A) c≤(Z^10)/(P/A) := min_le_right _ _
  have hδp : 0≤rejectionCapRadius Z (P/A) c := (rejectionCapRadius_pos hZp (div_pos hP hA) hc).le
  have hprod : M*(B/G)*rejectionCapRadius Z (P/A) c≤M*B*(Z^10/P) := by
    calc
      _ ≤ M*(B/A)*rejectionCapRadius Z (P/A) c :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hB hA hG) hM) hδp
      _ ≤ M*(B/A)*(Z^10/(P/A)) := mul_le_mul_of_nonneg_left hδ (by positivity)
      _ = _ := by field_simp; ring
  have hZ1030 : Z^10≤Z^30 := pow_le_pow_right₀ hZ (by norm_num)
  have hlevel : 1≤2-i/J := by
    have hh : i/J≤1 := (div_le_one hJ).mpr hi
    linarith
  calc
    _ ≤ 2*(Z^30/P)+M*B*(Z^30/P) := add_le_add_left
      (hprod.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hZ1030 hP.le) (by positivity))) _
    _ = (2+M*B)*(Z^30/P) := by ring
    _ ≤ Z^470*(Z^30/P) := mul_le_mul_of_nonneg_right hpay (by positivity)
    _ = Z^500/P := by rw [←mul_div_assoc,←pow_add]
    _ ≤ (2-i/J)*(Z^500/P) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hlevel (by positivity : 0≤Z^500/P)

/-- The actual lattice inverse diameter tolerance is an integer
ceiling. Its degree cardinal is a fixed constant times Z^(30d). -/
theorem bCanonical_lattice_tolerance {Z P base : ℝ}
    (hZ : 1≤Z) (hP : 0<P) (hb : 0<base) (d : ℕ) :
    ∃ k : ℕ, (base/P)⁻¹*(4*(2*(Z^30/P)))≤(k:ℝ) ∧
      ((2*k+1:ℕ):ℝ)^d≤(16/base+3)^d*Z^(30*d) := by
  let x := 8*Z^30/base
  have he : (base/P)⁻¹*(4*(2*(Z^30/P)))=x := by
    dsimp [x]
    rw [inv_div]
    field_simp
    ring
  let k := ⌈x⌉₊
  have hx : 0≤x := by dsimp [x]; positivity
  refine ⟨k,by rw [he]; exact Nat.le_ceil _,?_⟩
  have hk : (k:ℝ)≤x+1 := (Nat.ceil_lt_add_one hx).le
  have hZ30 : 1≤Z^30 := one_le_pow₀ hZ
  have h2 : ((2*k+1:ℕ):ℝ)≤(16/base+3)*Z^30 := by
    push_cast
    dsimp [x] at hk
    have hEq : 16/base*Z^30=2*(8*Z^30/base) := by ring
    have h : 2*(k:ℝ)+1 ≤ 16/base*Z^30+3 := by rw [hEq]; linarith
    have h3 : 3≤3*Z^30 := by linarith
    exact h.trans (by rw [add_mul]; linarith)
  exact (pow_le_pow_left₀ (by positivity) h2 d).trans_eq (by rw [mul_pow,pow_mul])

end
end Falconer
