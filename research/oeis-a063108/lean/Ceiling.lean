import Barrier

namespace OMA.DigitBarrier
open OMA.S_oeis_a063108 OMA.R_oeis_a063108_R1

theorem small_product {x h : ℕ} (hx : x < 10^h) : prodNonzeroDigits x ≤ 9^h := by
  have := step_bound hx
  simp only [step] at this
  omega

theorem double_small_product {x h : ℕ} (hx : x < 2*10^h) :
    prodNonzeroDigits x ≤ 9^h := by
  by_cases h0 : x < 10^h
  · exact small_product h0
  let r := x - 10^h
  have hr : r < 10^h := by dsimp [r]; omega
  have he : 1*10^h+r = x := by dsimp [r]; omega
  have hh := product_join (p:=1) hr
  rw [he, show prodNonzeroDigits 1 = 1 by decide, one_mul] at hh
  exact hh ▸ small_product hr

theorem barrier_ceiling {x : ℕ} (hx : x < 21111111111111111111) :
    step x ≤ 21350851717672992088 := by
  by_cases h0 : x < 20000000000000000000
  · have hh := double_small_product (h:=19) (x:=x) (by norm_num; exact h0)
    norm_num at hh
    unfold step
    omega
  by_cases h1 : x < 21000000000000000000
  · let r := x - 20000000000000000000
    have hr : r < 10^18 := by dsimp [r]; omega
    have hr' : r < 10^19 := by omega
    have he : 2*10^19+r = x := by dsimp [r]; omega
    have hh := product_join (p:=2) hr'
    rw [he, show prodNonzeroDigits 2 = 2 by decide] at hh
    have hc := small_product hr
    norm_num at hc
    unfold step
    omega
  · let r := x - 21000000000000000000
    have hr : r < 2*10^17 := by dsimp [r]; omega
    have hr' : r < 10^18 := by omega
    have he : 21*10^18+r = x := by dsimp [r]; omega
    have hh := product_join (p:=21) hr'
    rw [he, show prodNonzeroDigits 21 = 2 by decide] at hh
    have hc := double_small_product hr
    norm_num at hc
    unfold step
    omega

theorem barrier_ceiling_attained :
    step 19999999999999999999 = 21350851717672992088 := by decide +kernel

end OMA.DigitBarrier
