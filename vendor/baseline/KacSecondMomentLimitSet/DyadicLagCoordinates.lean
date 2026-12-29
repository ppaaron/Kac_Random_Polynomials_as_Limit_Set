import KacSecondMomentLimitSet.DyadicLagBandGeometry

set_option autoImplicit false

namespace KacSecondMomentLimitSet

def profileBandLagStart (k S i : ℕ) : ℕ := 2^(k+S*i)
def profileBandLagLength (k S i : ℕ) : ℕ := dyadicLagBandLength (k+S*i) S+1
def profileBandLagIndex (k S i : ℕ) (j : Fin (profileBandLagLength k S i)) : ℕ := profileBandLagStart k S i+j.val

theorem profile_band_lag_start_mono (k S : ℕ) : Monotone (profileBandLagStart k S) := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num : (1 : ℕ) ≤ 2) (Nat.add_le_add_left (Nat.mul_le_mul_left S hij) k)

theorem profile_band_lag_length_eq {S : ℕ} (hS : 1 ≤ S) (k i : ℕ) :
    profileBandLagStart k S i+profileBandLagLength k S i = profileBandLagStart k S (i+1) := by
  rw [profileBandLagStart,profileBandLagLength,←Nat.add_assoc,dyadic_lag_band_degree hS]
  congr 1
  ring

theorem profile_band_lag_index_bounds {S : ℕ} (hS : 1 ≤ S) (k i : ℕ)
    (j : Fin (profileBandLagLength k S i)) :
    profileBandLagStart k S i ≤ profileBandLagIndex k S i j ∧
      profileBandLagIndex k S i j < profileBandLagStart k S (i+1) := by
  have hLen := profile_band_lag_length_eq hS k i
  have hj := j.isLt
  dsimp only [profileBandLagIndex]
  omega

theorem profile_band_lag_index_injective {S : ℕ} (hS : 1 ≤ S) (k : ℕ) :
    Function.Injective (fun p : (i : ℕ) × Fin (profileBandLagLength k S i) => profileBandLagIndex k S p.1 p.2) := by
  intro p q h
  change profileBandLagIndex k S p.1 p.2 = profileBandLagIndex k S q.1 q.2 at h
  have hI : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with hLow | hEq | hHigh
    · have hBoundP := (profile_band_lag_index_bounds hS k p.1 p.2).2
      have hBoundQ := (profile_band_lag_index_bounds hS k q.1 q.2).1
      have hBetween : profileBandLagStart k S (p.1+1) ≤ profileBandLagStart k S q.1 :=
        profile_band_lag_start_mono k S (by omega)
      omega
    · exact hEq
    · have hBoundQ := (profile_band_lag_index_bounds hS k q.1 q.2).2
      have hBoundP := (profile_band_lag_index_bounds hS k p.1 p.2).1
      have hBetween : profileBandLagStart k S (q.1+1) ≤ profileBandLagStart k S p.1 :=
        profile_band_lag_start_mono k S (by omega)
      omega
  cases p with
  | mk i x =>
    cases q with
    | mk j y =>
      dsimp only at hI
      subst j
      congr
      apply Fin.ext
      change profileBandLagStart k S i+x.val = profileBandLagStart k S i+y.val at h
      omega

theorem reversed_fresh_band_index_after_previous (n h m N : ℕ) (hFresh : m+N+1 ≤ h)
    (j : Fin (N+1)) : n < n+h-(m+j.val) := by
  have hj := j.isLt
  omega

end KacSecondMomentLimitSet
