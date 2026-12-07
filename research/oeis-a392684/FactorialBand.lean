import FactorialCoins
namespace OMA.FactorialCoins
open Finset

private theorem from_anchors (k n : ℕ) (L : List ℕ) (len : L.length < k)
    (lo : L.sum + (k-L.length) ≤ n) (hi : n ≤ L.sum + k.descFactorial (k-L.length))
    (nonzero : ∀ a ∈ L, a ∣ k.factorial)
    (cover : ∀ z, z ∣ k.factorial → (∀ a ∈ L, a ∣ z) → z = k.factorial) :
    ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧ ∑ i, x i = n ∧ univ.lcm x = k.factorial := by
  obtain ⟨x,hx,hs⟩ := radix k (k-L.length) (n-L.sum) (by omega) (Nat.sub_le ..)
    (by omega) (by omega)
  let M := L ++ List.ofFn x
  have hlen : M.length = k := by simp [M]; omega
  have hsum : M.sum = n := by simp [M,List.sum_ofFn,hs]; omega
  have hd : ∀ a ∈ M, a ∣ k.factorial := by
    intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact nonzero _ h
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h; exact (hx i).2
  obtain ⟨y,hy,hySum,hyLcm⟩ : ∃ y : Fin M.length → ℕ, (∀ i, 0<y i) ∧
      ∑ i,y i=n ∧ univ.lcm y=k.factorial := by
    refine ⟨M.get,fun i => Nat.pos_of_dvd_of_pos (hd _ (M.get_mem i)) k.factorial_pos,?_,?_⟩
    · rw [← List.sum_ofFn,List.ofFn_get,hsum]
    · apply cover _ (Finset.lcm_dvd (fun i _ => hd _ (M.get_mem i)))
      intro a ha
      have ham : a ∈ M := List.mem_append_left _ ha
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ham
      exact Finset.dvd_lcm (Finset.mem_univ i)
  exact hlen ▸ ⟨y,hy,hySum,by simpa only [hlen] using hyLcm⟩

private theorem factorial_under (A H : ℕ) (T : List ℕ) (hA : 6 ≤ A)
    (hs : T.length+3 ≤ H) (hT : ∀ t ∈ T, H ≤ t) : (T.length+3).factorial ≤ A*T.prod := by
  induction T with
  | nil => simpa [show (3:ℕ).factorial=6 by decide] using hA
  | cons t T ih =>
    have ht := hT t (by simp)
    have h := ih (by simp at hs; omega) (fun x hx => hT x (by simp [hx]))
    have h' := Nat.mul_le_mul (show T.length+3+1 ≤ t by simp at hs; omega) h
    simpa [Nat.factorial_succ (T.length+3),Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc,
      Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h'

private theorem anchor_chain (k n A C : ℕ) (T : List ℕ) (hk : 7 ≤ k)
    (hA : k ≤ A) (ha : 2 ∣ A) (hC : k ≤ C)
    (hs : T.length+2 ≤ (k+1)/2) (hT : ∀ t ∈ T, (k+1)/2 ≤ t)
    (prod : A*(C*T.prod)=k.factorial)
    (cover : ∀ z, z ∣ k.factorial → A ∣ z → C ∣ z → (∀ a ∈ T, a ∣ z) → z=k.factorial)
    (lo : A+C+T.sum + (k-(T.length+2)) ≤ n) (hi : n ≤ 2*k.factorial) :
    ∃ x : Fin k → ℕ, (∀ i,0<x i) ∧ ∑ i,x i=n ∧ univ.lcm x=k.factorial := by
  induction T generalizing C with
  | nil =>
    simp only [List.length_nil,List.sum_nil,List.prod_nil,Nat.mul_one,Nat.add_zero] at *
    have half : k.descFactorial (k-2) * 2 = k.factorial := by
      have h := Nat.factorial_mul_descFactorial (n:=k) (k:=k-2) (Nat.sub_le ..)
      rwa [show k-(k-2)=2 by omega, show Nat.factorial 2 = 2 by decide,Nat.mul_comm] at h
    let F := k.factorial
    have hF : 2*(F/2)=F := by dsimp [F]; omega
    have hrad : k.descFactorial (k-2)= F/2 := by dsimp [F]; omega
    have dA : A ∣ F := ⟨C,prod.symm⟩
    have dC : C ∣ F := ⟨A,by simpa [Nat.mul_comm] using prod.symm⟩
    by_cases small : n ≤ A+C+F/2
    · apply from_anchors k n [A,C] (by simp; omega) (by simpa using lo) (by simpa [hrad] using small)
      · simpa using (And.intro dA dC)
      · intro z dz hz
        exact cover z dz (hz _ (by simp)) (hz _ (by simp)) (by simp)
    have dH : F/2 ∣ F := ⟨2,by omega⟩
    have CH : C ∣ F/2 := by
      obtain ⟨u,hu⟩ := ha
      refine ⟨u,?_⟩
      have he : 2*(C*u)=F := by dsimp [F]; rw [← prod,hu]; ac_rfl
      omega
    by_cases above : n ≤ A+F/2+F/2
    · apply from_anchors k n [A,F/2] (by simp; omega) (by simp; omega)
        (by simpa [hrad,Nat.add_assoc] using above)
      · simpa using (And.intro dA dH)
      · intro z dz hz
        exact cover z dz (hz _ (by simp)) (CH.trans (hz _ (by simp))) (by simp)
    · exact factorial_band k n (by omega) (by change F+(k-1)≤n; omega) hi
  | cons t T ih =>
    simp only [List.length_cons,List.sum_cons,List.prod_cons] at *
    let s := T.length+3
    have hlen : s<k := by dsimp [s]; omega
    have ht := hT t (by simp)
    have htpos : 0<t := by omega
    have ht' : ∀ a ∈ T, (k+1)/2≤a := fun a ha => hT a (by simp [ha])
    have hrem := factorial_under A ((k+1)/2) T (by omega) (by omega) ht'
    have hf := Nat.factorial_mul_descFactorial (n:=k) (k:=k-s) (Nat.sub_le ..)
    rw [show k-(k-s)=s by omega] at hf
    have merge : C*t ≤ k.descFactorial (k-s) := by
      apply Nat.le_of_mul_le_mul_left (c:=s.factorial) _ (Nat.factorial_pos s)
      rw [hf]
      calc s.factorial * (C*t) ≤ (A*T.prod)*(C*t) := Nat.mul_le_mul_right _ hrem
           _ = k.factorial := by rw [← prod]; ac_rfl
    by_cases small : n ≤ A+C+t+T.sum+k.descFactorial (k-s)
    · apply from_anchors k n (A::C::t::T) (by simpa [s] using hlen)
        (by simpa [Nat.add_assoc] using lo) (by simpa [s,Nat.add_assoc] using small)
      · intro a ham
        have hm : a ∣ (A::C::t::T).prod := List.dvd_prod ham
        simpa [prod] using hm
      · intro z dz hz
        exact cover z dz (hz _ (by simp)) (hz _ (by simp))
          (fun a ha => hz _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)))
    · apply ih (C*t) (Nat.le_trans hC (Nat.le_mul_of_pos_right C htpos)) (by omega) ht'
        (by rw [← prod]; ac_rfl)
      · intro z dz dA dCt rest
        apply cover z dz dA (dvd_trans (dvd_mul_right ..) dCt)
        intro a ha
        rcases List.mem_cons.mp ha with rfl|h
        · exact (dvd_mul_left ..).trans dCt
        · exact rest _ h
      · dsimp [s] at merge small
        omega

private theorem prime_card (k : ℕ) : k.factorial.primeFactors.card ≤ (k+1)/2 := by
  classical
  let P := k.factorial.primeFactors
  let f := fun p : ℕ => if p=2 then 0 else p/2
  have inj : Set.InjOn f P := by
    intro p hp q hq h
    have pp := Nat.prime_of_mem_primeFactors hp
    have pq := Nat.prime_of_mem_primeFactors hq
    have hp' := pp.two_le
    have hq' := pq.two_le
    dsimp [f] at h
    by_cases a : p=2 <;> by_cases b : q=2 <;> simp [a,b] at h ⊢
    · omega
    · omega
    · obtain ⟨u,hu⟩ := pp.odd_of_ne_two a
      obtain ⟨v,hv⟩ := pq.odd_of_ne_two b
      omega
  have sub : P.image f ⊆ range ((k+1)/2) := by
    intro b hb
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
    have pp := Nat.prime_of_mem_primeFactors hp
    have pk := pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
    apply mem_range.mpr
    by_cases a : p=2
    · simp [f,a]; omega
    · obtain ⟨u,hu⟩ := pp.odd_of_ne_two a
      simp [f,a]; omega
  have := card_le_card sub
  simpa [card_image_of_injOn inj,P] using this

private theorem prime_exp_floor {k p : ℕ} (hp : p.Prime) : k/p ≤ k.factorial.factorization p := by
  have hm := (Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero (p*(k/p))) k.factorial_ne_zero).2
    (Nat.factorial_dvd_factorial (Nat.mul_div_le k p))
  have hh := hm p
  rw [Nat.factorization_factorial_mul hp] at hh
  omega

private theorem multiple_le_pow {p : ℕ} (hp : 2≤p) (j : ℕ) : p*j ≤ p^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    cases j with
    | zero => simp
    | succ j =>
      have hj : p≤p*(j+1) := by nlinarith
      rw [Nat.mul_succ,pow_succ]
      nlinarith

private theorem large_piece {k p : ℕ} (hp : p.Prime) (hpk : p≤k) :
    (k+1)/2 ≤ p^k.factorial.factorization p := by
  have pq : 1≤k/p := (Nat.le_div_iff_mul_le hp.pos).2 (by simpa)
  have big := multiple_le_pow hp.two_le (k/p)
  have mult := Nat.div_add_mod k p
  have rem := Nat.mod_lt k hp.pos
  have small : p≤p*(k/p) := by nlinarith
  have exp := Nat.pow_le_pow_right hp.pos (prime_exp_floor (k:=k) hp)
  omega

private theorem two_big (k : ℕ) (hk : 7≤k) : k ≤ 2^k.factorial.factorization 2 := by
  have exp := Nat.pow_le_pow_right (by decide : 0<2) (prime_exp_floor (k:=k) Nat.prime_two)
  suffices h : ∀ a : ℕ, 3≤a → 2*a+1 ≤ 2^a by
    have := h (k/2) (by omega); omega
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

private theorem three_big (k : ℕ) (hk : 7≤k) : k ≤ 3^k.factorial.factorization 3 := by
  have exp := Nat.pow_le_pow_right (by decide : 0<3) (prime_exp_floor (k:=k) Nat.prime_three)
  suffices h : ∀ a : ℕ, 2≤a → 3*a+2 ≤ 3^a by
    have := h (k/3) (by omega); omega
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih => rw [pow_succ]; omega

/-- Every total from the minimum feasible sum through twice the factorial is obtained
with the first block of consecutive factors alone. -/
theorem full_band (k n : ℕ) (hk : 7≤k)
    (lo : k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1) ≤ n)
    (hi : n≤2*k.factorial) :
    ∃ x : Fin k → ℕ, (∀ i,0<x i) ∧ ∑ i,x i=n ∧ univ.lcm x=k.factorial := by
  classical
  let P := k.factorial.primeFactors
  let R := (P.erase 2).erase 3
  let w := fun p : ℕ => p^k.factorial.factorization p
  let T := R.toList.map w
  have h2 : 2∈P := Nat.prime_two.mem_primeFactors
    (Nat.prime_two.dvd_factorial.mpr (by omega)) k.factorial_ne_zero
  have h3 : 3∈P.erase 2 := mem_erase.mpr ⟨by decide,Nat.prime_three.mem_primeFactors
    (Nat.prime_three.dvd_factorial.mpr (by omega)) k.factorial_ne_zero⟩
  have rep : insert 2 (insert 3 R)=P := by
    dsimp [R]
    rw [insert_erase h3,insert_erase h2]
  have h3R : 3∉R := Finset.notMem_erase _ _
  have h2R : 2∉insert 3 R := by rw [show insert 3 R=P.erase 2 from insert_erase h3];simp
  have len : T.length+2=P.card := by
    rw [← rep,card_insert_of_notMem h2R,card_insert_of_notMem h3R]
    simp [T]
  have ze (p : ℕ) (hp : p∈P) : 0<w p := pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
  have HS : w 2+w 3+T.sum = ∑ p ∈ P,w p := by
    rw [←rep,sum_insert h2R,sum_insert h3R]
    dsimp [T]; rw [Finset.sum_map_toList]; exact Nat.add_assoc ..
  have total : ∑ p ∈ P,w p = (∑ p ∈ P,(w p-1))+P.card := by
    calc ∑ p ∈ P,w p = ∑ p ∈ P,((w p-1)+1) := sum_congr rfl (fun p hp => by have := ze p hp; omega)
         _ = _ := by simp [sum_add_distrib]
  have HP : w 2*(w 3*T.prod)=k.factorial := by
    calc _ = ∏ p ∈ P, w p := by
           rw [←rep,prod_insert h2R,prod_insert h3R]
           dsimp [T]; rw [Finset.prod_map_toList]
         _ = k.factorial := (Nat.prod_primeFactors_pow_factorization k.factorial_ne_zero).symm
  have he : 2∣w 2 := by
    have exp := prime_exp_floor (k:=k) Nat.prime_two
    have pos : 0<k.factorial.factorization 2 := by omega
    exact dvd_pow_self _ pos.ne'
  have card := prime_card k
  change P.card ≤ _ at card
  change k + ∑ p ∈ P, (w p-1) ≤ n at lo
  apply anchor_chain k n (w 2) (w 3) T hk (two_big k hk) he (three_big k hk) (by omega) _ HP _ (by omega) hi
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    have hpP : p∈P := mem_of_mem_erase (mem_of_mem_erase (Finset.mem_toList.mp hp))
    have pp := Nat.prime_of_mem_primeFactors hpP
    exact large_piece pp (pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hpP))
  · intro d hd d2 d3 dT
    apply Nat.dvd_antisymm hd
    have dn : d≠0 := fun h => k.factorial_ne_zero (by simpa [h] using hd)
    apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero dn).1
    intro p
    by_cases hp : p∈P
    · apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization dn).1
      rw [← rep,mem_insert,mem_insert] at hp
      rcases hp with rfl|rfl|hp
      · exact d2
      · exact d3
      · exact dT _ (List.mem_map.mpr ⟨p,Finset.mem_toList.mpr hp,rfl⟩)
    · have h : p∉k.factorial.factorization.support := by rwa [Nat.support_factorization]
      simp [Finsupp.notMem_support_iff.mp h]
end OMA.FactorialCoins
