import KacLimitSet2611.IntegerMonicSquareFactor
import KacLimitSet2611.RealRootMultiplicity

/-! Extract the full square part of an integer polynomial. Its degree
controls the excess of algebraic multiplicity over distinct roots. -/
open Polynomial Filter MeasureTheory Set
open scoped Topology

namespace KacLimitSet2611

theorem exists_integer_monic_square_part_and_separable_remainder {p : ℤ[X]}
    (hp : p.Monic) (hc : IsUnit (p.coeff 0)) :
    ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧ p=f^2*g ∧ (g.map (algebraMap ℤ ℚ)).Separable := by
  let T (n : ℕ) := ∀ p : ℤ[X], p.natDegree=n → p.Monic → IsUnit (p.coeff 0) →
    ∃ f g : ℤ[X], f.Monic ∧ g.Monic ∧ p=f^2*g ∧ (g.map (algebraMap ℤ ℚ)).Separable
  have ht (n : ℕ) : T n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p hn hp hC
      by_cases hs : (p.map (algebraMap ℤ ℚ)).Separable
      · exact ⟨1,p,monic_one,hp,by simp,hs⟩
      obtain ⟨F,hFm,hFn,_,r,he⟩ := exists_monic_integer_square_factor_of_not_separable hp hC hs
      have hMr : r.Monic := (hFm.pow 2).of_mul_monic_left (he ▸ hp)
      have hCr : IsUnit (r.coeff 0) := by
        have hh := hC
        rw [he,mul_coeff_zero] at hh
        exact isUnit_of_mul_isUnit_right hh
      have hdeg : p.natDegree=2*F.natDegree+r.natDegree := by
        rw [he,(hFm.pow 2).natDegree_mul hMr,natDegree_pow]
      obtain ⟨f,g,hfm,hgm,hr,hsep⟩ := ih r.natDegree (by omega) r rfl hMr hCr
      refine ⟨F*f,g,hFm.mul hfm,hgm,?_ ,hsep⟩
      rw [he,hr,mul_pow,mul_assoc]
  exact ht _ p rfl hp hc

theorem realRootCountWithMultiplicity_sub_le_of_small_square_part {p : ℤ[X]}
    (hp : p.Monic) (hc : IsUnit (p.coeff 0))
    (h : ∀ f : ℤ[X], f.Monic → IsUnit (f.coeff 0) → f^2 ∣ p → f.natDegree≤1)
    (A : Set ℝ) :
    realRootCountWithMultiplicity (p.map (algebraMap ℤ ℝ)) A ≤
      realRootCount (p.map (algebraMap ℤ ℝ)) A+2 := by
  classical
  obtain ⟨f,g,hf,hg,hp',hs⟩ := exists_integer_monic_square_part_and_separable_remainder hp hc
  have hfd : f^2 ∣ p := ⟨g,hp'⟩
  have hU : IsUnit (f.coeff 0) := by
    have hh := hc
    rw [hp',mul_coeff_zero,pow_two,mul_coeff_zero] at hh
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hh)
  have hDn := h f hf hU hfd
  let F := f.map (algebraMap ℤ ℝ)
  let G := g.map (algebraMap ℤ ℝ)
  let P := p.map (algebraMap ℤ ℝ)
  have hP : P=F^2*G := by simp only [P,F,G,hp',Polynomial.map_mul,Polynomial.map_pow]
  have hF : F≠0 := (hf.map _).ne_zero
  have hG : G≠0 := (hg.map _).ne_zero
  have hGS : G.Separable := by
    have hG' : (g.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℝ) = G := by
      rw [Polynomial.map_map]
      change g.map ((algebraMap ℚ ℝ).comp (algebraMap ℤ ℚ))=g.map (algebraMap ℤ ℝ)
      rw [←IsScalarTower.algebraMap_eq ℤ ℚ ℝ]
    rw [←hG']
    exact hs.map
  have hmono : realRootCount G A≤realRootCount P A := by
    have hd : G ∣ P := ⟨F^2,by rw [hP,mul_comm]⟩
    have hroot := Polynomial.roots.le_of_dvd (show P≠0 from (hp.map _).ne_zero) hd
    unfold realRootCount
    apply Finset.card_le_card
    intro a ha
    simp only [Finset.mem_filter,Multiset.mem_toFinset] at ha ⊢
    exact ⟨Multiset.mem_of_le hroot ha.1,ha.2⟩
  have hSmall : realRootCountWithMultiplicity (F^2) A≤2 := by
    unfold realRootCountWithMultiplicity
    apply (Multiset.card_le_card (Multiset.filter_le _ _)).trans
    rw [Polynomial.roots_pow,Multiset.card_nsmul]
    have hD : F.natDegree≤1 := (Polynomial.natDegree_map_le).trans hDn
    have hCd := F.card_roots'
    omega
  have he : realRootCountWithMultiplicity P A =
      realRootCountWithMultiplicity (F^2) A+realRootCount G A := by
    rw [←realRootCountWithMultiplicity_eq_of_nodup (Polynomial.nodup_roots hGS) A]
    unfold realRootCountWithMultiplicity
    rw [hP,Polynomial.roots_mul (mul_ne_zero (pow_ne_zero 2 hF) hG),Multiset.filter_add,Multiset.card_add]
  change realRootCountWithMultiplicity P A≤realRootCount P A+2
  rw [he]
  omega

end KacLimitSet2611
