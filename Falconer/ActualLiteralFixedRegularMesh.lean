import Falconer.ActualLiteralNamedPolyAbsorb
import Mathlib.Tactic
namespace Falconer
noncomputable section

/-- Exact fixed number of physical dyadic mesh intervals, assigning
the remainder to the last interval instead of introducing a fractional
depth or a second unrelated regularization. -/
def actualLiteralFixedRegularDepth (N J i:ℕ) : ℕ :=
  (J-i)*(N/J)+if i<J then N%J else 0

theorem actualLiteralFixedRegularDepth_spec (N J:ℕ) (hJ:0<J) (hNJ:J≤N) :
    let D := actualLiteralFixedRegularDepth N J
    D 0=N ∧ D J=0 ∧ (∀ i,D (i+1)≤D i) ∧
      (∀ i<J,D (i+1)<D i) ∧ ∀ i<J,D i-D (i+1)≤N/J+J := by
  dsimp only
  let q := N/J
  let r := N%J
  have hN : J*q+r=N := Nat.div_add_mod N J
  have hr : r<J := Nat.mod_lt _ hJ
  have hq : 0<q := Nat.div_pos hNJ hJ
  have hgap (i:ℕ) (hi:i<J) : actualLiteralFixedRegularDepth N J i=
      actualLiteralFixedRegularDepth N J (i+1)+q+(if i+1=J then r else 0) := by
    unfold actualLiteralFixedRegularDepth
    rw [if_pos hi]
    by_cases he:i+1=J
    · rw [if_pos he,if_neg (by omega : ¬i+1<J),he,show J-i=1 by omega,Nat.sub_self]
      simp [q,r,Nat.add_assoc]
    · rw [if_neg he,if_pos (by omega : i+1<J),show J-i=J-(i+1)+1 by omega]
      simp [Nat.add_mul,q,r]
      omega
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa [actualLiteralFixedRegularDepth,if_pos hJ,q,r] using hN
  · simp [actualLiteralFixedRegularDepth]
  · intro i
    by_cases hi:i<J
    · have hh := hgap i hi
      omega
    · have h1 : J-i=0 := Nat.sub_eq_zero_of_le (by omega)
      have h2 : J-(i+1)=0 := Nat.sub_eq_zero_of_le (by omega)
      simp [actualLiteralFixedRegularDepth,h1,h2,hi,show ¬i+1<J by omega]
  · intro i hi
    have hh := hgap i hi
    omega
  · intro i hi
    have hh := hgap i hi
    split at hh <;> omega

/-- Choose a fixed mesh count first and a single sufficiently large N
threshold afterwards. The literal normalized interpolation error
(J+1+d maxgap)/N is uniformly below the desired independent err. -/
theorem actualLiteral_fixed_regular_mesh_budget (d:ℕ) (err:ℝ) (herr:0<err) :
    ∃ J>0, ∃ N₀:ℕ, ∀ N≥N₀,
      0<N ∧ J≤N ∧
      let depth := actualLiteralFixedRegularDepth N J
      depth 0=N ∧ depth J=0 ∧ (∀ i,depth (i+1)≤depth i) ∧
        (∀ i<J,depth (i+1)<depth i) ∧
          ∀ i<J,(J:ℝ)+1+(d:ℝ)*((depth i:ℝ)-(depth (i+1):ℝ))≤(N:ℝ)*err := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (max 1 (2*(d:ℝ)/err))
  have hJp : 0<J := by exact_mod_cast (show (0:ℝ)<J by linarith [le_max_left (1:ℝ) (2*d/err)])
  have hJr : 0<(J:ℝ) := by positivity
  have hJcost : (d:ℝ)/J≤err/2 := by
    apply (div_le_iff₀ hJr).mpr
    have H : 2*(d:ℝ)/err<(J:ℝ) := (le_max_right _ _).trans_lt hJ
    have H' := (div_lt_iff₀ herr).mp H
    nlinarith
  obtain ⟨L,hL⟩ := exists_nat_gt (2*((J:ℝ)+1+d*(J:ℝ))/err)
  refine ⟨J,hJp,max J (max 1 L),?_⟩
  intro N hN
  have hNJ : J≤N := (le_max_left _ _).trans hN
  have hNp : 0<N := by omega
  obtain ⟨h0,hend,hmono,hstrict,hgap⟩ := actualLiteralFixedRegularDepth_spec N J hJp hNJ
  refine ⟨hNp,hNJ,h0,hend,hmono,hstrict,?_⟩
  intro i hi
  have hNk : (L:ℝ)≤N := by exact_mod_cast (show L≤N by omega)
  have hconst : (J:ℝ)+1+d*(J:ℝ)≤(N:ℝ)*err/2 := by
    have HH := (div_lt_iff₀ herr).mp hL
    have HN := mul_le_mul_of_nonneg_right hNk herr.le
    nlinarith
  have hfloor : ((N/J:ℕ):ℝ)≤(N:ℝ)/J := by
    apply (le_div_iff₀ hJr).mpr
    exact_mod_cast (Nat.div_mul_le_self N J)
  have hg : ((actualLiteralFixedRegularDepth N J i):ℝ)-
      actualLiteralFixedRegularDepth N J (i+1)≤((N/J:ℕ):ℝ)+J := by
    have hg' : ((actualLiteralFixedRegularDepth N J i-actualLiteralFixedRegularDepth N J (i+1):ℕ):ℝ)≤
        ((N/J:ℕ):ℝ)+J := by exact_mod_cast hgap i hi
    rwa [Nat.cast_sub (hmono i)] at hg'
  have h₁ := mul_le_mul_of_nonneg_left (hg.trans (add_le_add_right hfloor _)) (show 0≤(d:ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hJcost (show 0≤(N:ℝ) by positivity)
  have he : (d:ℝ)*((N:ℝ)/J)=N*((d:ℝ)/J) := by ring
  rw [mul_add,he] at h₁
  linarith
end
end Falconer
