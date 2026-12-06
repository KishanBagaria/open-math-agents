import Lean

/-!
# Angular concentration and upper growth for A236266

The main theorem `OMA.Angular.greedy_above` concerns the actual greedy recursion.
It gives arbitrarily late n with 31*n < 30*greedy n.
The MathOverflow question about two visits to each height remains open.

Original sequence by Alois P. Heinz: https://oeis.org/A236266 .
Related growth bound 469/468 by @jh005479-sudo: https://github.com/lefttosolve2/open-math-agents/pull/160660 .
-/


namespace OMA.Angular

/-- Integer lines of any fixed nonvertical slope contain at most two points. -/
def GeneralPosition (f : Nat → Int) : Prop :=
  ∀ (q : Nat), 0<q → ∀ p : Int, ∀ i j k : Nat,
    (q:Int)*f i-p*i=(q:Int)*f j-p*j →
    (q:Int)*f j-p*j=(q:Int)*f k-p*k → i=j ∨ j=k ∨ i=k

theorem two_of_constant {f : Nat → Int} (hf : GeneralPosition f)
    {q : Nat} (hq : 0<q) {p v : Int} {L : List Nat} (hd : L.Nodup)
    (h : ∀ i∈L, (q:Int)*f i-p*i=v) : L.length≤2 := by
  cases L with
  | nil => simp
  | cons x l =>
    cases l with
    | nil => simp
    | cons y l =>
      cases l with
      | nil => simp
      | cons z l =>
        have hx:=h x (by simp)
        have hy:=h y (by simp)
        have hz:=h z (by simp)
        have hxy : x≠y := by intro e;exact (List.nodup_cons.mp hd).1 (by simp [e])
        have hxz : x≠z := by intro e;exact (List.nodup_cons.mp hd).1 (by simp [e])
        have hyz : y≠z := by intro e;exact (List.nodup_cons.mp (List.nodup_cons.mp hd).2).1 (by simp [e])
        rcases hf _ hq p x y z (hx.trans hy.symm) (hy.trans hz.symm) with e|e|e <;> contradiction

private theorem complementary_length {α : Type} (p : α→Bool) (L : List α) :
    (L.filter p).length+(L.filter (fun a => !p a)).length=L.length := by
  induction L with
  | nil => rfl
  | cons x L ih => cases h:p x <;> simp [h] <;> omega

private theorem slots {f : Nat → Int} (hf : GeneralPosition f) {q : Nat} (hq : 0<q) (p : Int)
    (V : List Int) (L : List Nat) (hd : L.Nodup)
    (h : ∀ i∈L, (q:Int)*f i-p*i∈V) : L.length≤2*V.length := by
  induction V generalizing L with
  | nil =>
    cases L with
    | nil => simp
    | cons x L => exact False.elim (List.not_mem_nil (h x (by simp)))
  | cons v vs ih =>
    let sel := fun i => decide ((q:Int)*f i-p*i=v)
    have le := two_of_constant hf hq (p:=p) (v:=v)
      (List.filter_sublist.nodup hd : (L.filter sel).Nodup)
      (fun i hi => of_decide_eq_true (List.mem_filter.mp hi).2)
    have rem := ih (L.filter (fun i => !sel i)) (List.filter_sublist.nodup hd) (by
      intro i hi
      obtain ⟨hli,hno⟩:=List.mem_filter.mp hi
      rcases List.mem_cons.mp (h _ hli) with e|hit
      · simp [sel,e] at hno
      · exact hit)
    have add := complementary_length sel L
    simp only [List.length_cons]
    omega

/-- A strip with integer intercepts from a through b contains at most twice
the number of available intercepts. -/
theorem strip_count {f : Nat → Int} (hf : GeneralPosition f) {q : Nat} (hq : 0<q)
    (p a b : Int) (hab : a≤b) (L : List Nat) (hd : L.Nodup)
    (inside : ∀ i∈L, a≤(q:Int)*f i-p*i ∧ (q:Int)*f i-p*i≤b) :
    (L.length : Int) ≤ 2*(b-a+1) := by
  let V := (List.range (b-a+1).toNat).map (fun i : Nat => a+(i:Int))
  have le := slots hf hq p V L hd (by
    intro i hi
    let v:=(q:Int)*f i-p*i
    have hh := inside i hi
    exact List.mem_map.mpr ⟨(v-a).toNat,List.mem_range.mpr (by dsimp [v];omega),by dsimp [v];omega⟩)
  simp only [V,List.length_map,List.length_range] at le
  omega

private theorem collide (K : Nat) (g : Nat→Nat) (h : ∀ i≤K, g i<K) :
    ∃ i j, i<j ∧ j≤K ∧ g i=g j := by
  apply Classical.byContradiction
  intro no
  have inj : ∀ x∈List.range (K+1), ∀ y∈List.range (K+1), g x=g y → x=y := by
    intro x hx y hy he
    have hx':=List.mem_range.mp hx
    have hy':=List.mem_range.mp hy
    by_cases e:x<y
    · exact False.elim (no ⟨x,y,e,by omega,he⟩)
    by_cases e:y<x
    · exact False.elim (no ⟨y,x,e,by omega,he.symm⟩)
    omega
  have nd : ((List.range (K+1)).map g).Nodup := by
    apply List.pairwise_map.mpr
    exact List.Pairwise.imp_of_mem (fun hx hy hn he => hn (inj _ hx _ hy he)) List.nodup_range
  have le := nd.length_le_of_subset (l₂ := List.range K) (by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (h i (by have := List.mem_range.mp hi;omega)))
  simp at le
  omega

/-- A discrete Dirichlet approximation for angular bins of width 1/K². -/
theorem approximate (K : Nat) (hK : 0<K) (a : Int) :
    ∃ q : Nat, 0<q ∧ q≤K ∧ ∃ p : Int,
      -(K:Int)<q*a-p*((K:Int)*K) ∧ q*a-p*((K:Int)*K)<K := by
  let k : Int := K
  let m := k*k
  have hk : 0<k := by dsimp [k]; omega
  have hm : 0<m := Int.mul_pos hk hk
  let r (i : Nat) := (a*i)%m
  let g (i : Nat) := ((r i)/k).toNat
  have rem (i : Nat) : 0≤r i := Int.emod_nonneg _ (by omega)
  have coin (i : Nat) : (g i : Int) = (r i)/k :=
    Int.toNat_of_nonneg (Int.ediv_nonneg (rem i) (by omega))
  obtain ⟨i,j,hij,hj,e⟩ := collide K g (fun i _ => by
    have := (Int.ediv_lt_iff_lt_mul hk).mpr (Int.emod_lt_of_pos (a*i) hm)
    change (r i)/k < k at this
    have := coin i
    dsimp [k] at *; omega)
  have splits (i : Nat) := Int.emod_add_mul_ediv (r i) k
  have d0 : r j-r i = (r j)%k-(r i)%k := by
    have eq : r i/k=r j/k := by rw [← coin i,← coin j,e]
    have si:=splits i
    have sj:=splits j
    rw [eq] at si
    omega
  let p := a*j/m-a*i/m
  refine ⟨j-i,by omega,by omega,p,?_⟩
  have splitI:=Int.emod_add_mul_ediv (a*i) m
  have splitJ:=Int.emod_add_mul_ediv (a*j) m
  change r i+m*(a*i/m)=a*i at splitI
  change r j+m*(a*j/m)=a*j at splitJ
  have val : ((j-i:Nat):Int)*a-p*((K:Int)*K)=r j-r i := by
    rw [Int.natCast_sub (by omega)]
    change ((j:Int)-i)*a-(a*j/m-a*i/m)*m=r j-r i
    grind +ring
  rw [val,d0]
  have h1:=Int.emod_nonneg (r i) (by omega : k≠0)
  have h2:=Int.emod_nonneg (r j) (by omega : k≠0)
  have h3:=Int.emod_lt_of_pos (r i) hk
  have h4:=Int.emod_lt_of_pos (r j) hk
  dsimp [k] at *; omega

/-- Every angular bin of width 1/K² contains at most 6T+2 indices up to KT.
The estimate is uniform in the bin, hence also applies to bins moving with T. -/
theorem angular_count {f : Nat → Int} (hf : GeneralPosition f)
    (K T : Nat) (hK : 0<K) (a : Int) (L : List Nat) (hd : L.Nodup)
    (h : ∀ i∈L, i≤K*T ∧ a*i≤(K:Int)*K*f i ∧ (K:Int)*K*f i≤(a+1)*i) :
    L.length ≤ 6*T+2 := by
  obtain ⟨q,hq,hqk,p,el,eu⟩ := approximate K hK a
  have kp : (0:Int)<K := by omega
  have qp : (0:Int)≤q := by omega
  have kk := Int.mul_pos kp kp
  have count := strip_count hf hq p (-(T:Int)) (2*T) (by omega) L hd (by
    intro i hi
    obtain ⟨bi,lo,up⟩ := h i hi
    have ii : (0:Int)≤i := by omega
    have bi' : (i:Int)≤(K:Int)*T := by exact_mod_cast bi
    let x := (K:Int)*K*f i - a*i
    let e := (q:Int)*a - p*((K:Int)*K)
    have xl : 0≤x := by dsimp [x];omega
    have xu : x≤i := by dsimp [x]; grind +ring
    have el' : -(K:Int)≤e := by dsimp [e];omega
    have eu' : e≤K := by dsimp [e];omega
    have z₀ := Int.mul_nonneg qp xl
    have z₁ := Int.mul_le_mul_of_nonneg_left xu qp
    have z₂ := Int.mul_le_mul_of_nonneg_right (show (q:Int)≤K by omega) ii
    have z₃ := Int.mul_le_mul_of_nonneg_right el' ii
    have z₄ := Int.mul_le_mul_of_nonneg_right eu' ii
    have z₅ := Int.mul_le_mul_of_nonneg_left bi' (Int.le_of_lt kp)
    have ident : (K:Int)*K*((q:Int)*f i-p*i)=(q:Int)*x+e*i := by dsimp [x,e];grind +ring
    constructor <;> apply Int.le_of_mul_le_mul_left (a := (K:Int)*K) _ kk <;>
      rw [ident] <;> grind +ring)
  omega

/-- Convert the ordered determinant predicate in the official A236266 statement. -/
theorem of_no_collinear {f : Nat → Int}
    (h : ∀ i j k : Nat, i<j → j<k →
      (f j-f i)*((k:Int)-j) ≠ (f k-f j)*((j:Int)-i)) : GeneralPosition f := by
  intro q hq p i j k e₁ e₂
  apply Classical.byContradiction
  intro non
  have bad (a b c : Nat) (hab : a<b) (hbc : b<c)
      (h₁ : (q:Int)*f a-p*a = (q:Int)*f b-p*b)
      (h₂ : (q:Int)*f b-p*b = (q:Int)*f c-p*c) : False := by
    apply h a b c hab hbc
    apply Int.eq_of_mul_eq_mul_left (a := (q:Int)) (by omega : (q:Int)≠0)
    have eq₁ : (q:Int)*(f b-f a)=p*((b:Int)-a) := by grind +ring
    have eq₂ : (q:Int)*(f c-f b)=p*((c:Int)-b) := by grind +ring
    rw [←Int.mul_assoc,←Int.mul_assoc,eq₁,eq₂]
    grind +ring
  have all := e₁.trans e₂
  rcases (show (i<j ∧ j<k) ∨ (k<j ∧ j<i) ∨ (i<k ∧ k<j) ∨
     (j<k ∧ k<i) ∨ (k<i ∧ i<j) ∨ (j<i ∧ i<k) by omega) with h|h|h|h|h|h
  · exact bad i j k h.1 h.2 e₁ e₂
  · exact bad k j i h.1 h.2 e₂.symm e₁.symm
  · exact bad i k j h.1 h.2 all e₂.symm
  · exact bad j k i h.1 h.2 e₂ all.symm
  · exact bad k i j h.1 h.2 all.symm e₁
  · exact bad j i k h.1 h.2 e₁.symm all

end OMA.Angular


namespace OMA.Angular

/-- Reciprocal on positive inputs, extended by zero. -/
def reciprocal (x : Rat) : Rat := if 0<x then x⁻¹ else 0

theorem recip_nonneg (x : Rat) : 0≤reciprocal x := by
  unfold reciprocal
  split <;> grind [Rat.inv_pos]

theorem inv_antitone {a b : Rat} (h:0<a) (hle:a≤b) : b⁻¹ ≤ a⁻¹ := by
  have bp:0<b:=by grind
  have ha:=Rat.mul_inv_cancel a (show a≠0 by grind)
  have hb:=Rat.mul_inv_cancel b (show b≠0 by grind)
  have h₁ := Rat.mul_le_mul_of_nonneg_right hle (show 0≤a⁻¹ by have:=Rat.inv_pos.mpr h; grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_right h₁ (show 0≤b⁻¹ by have:=Rat.inv_pos.mpr bp; grind)
  rw [ha,show b*a⁻¹*b⁻¹=(b*b⁻¹)*a⁻¹ by grind +ring,hb,Rat.one_mul,Rat.one_mul] at h₂
  exact h₂

private theorem low_aux (s x : Rat) (hs : 0<s) (hs1 : s<1) (hx : 0<x)
    (eq : x*x=(2*s-1)*(2*s-1)) :
    (19:Rat)/4≤s⁻¹+(1-s)⁻¹+(1/8)*x⁻¹ := by
  have hns : 0<1-s := by grind
  have h1 := Rat.mul_inv_cancel s (by grind)
  have h2 := Rat.mul_inv_cancel (1-s) (by grind)
  have h3 := Rat.mul_inv_cancel x (by grind)
  have hden := Rat.mul_pos hs hns
  have xx : 0≤x*x := Rat.mul_nonneg (by grind) (by grind)
  have h4 := Rat.mul_nonneg xx xx
  have first : 4+4*x*x ≤ s⁻¹+(1-s)⁻¹ := by
    apply Rat.le_of_mul_le_mul_left (c:=s*(1-s)) _ hden
    have left : s*(1-s)*(4+4*x*x)=1-x*x*(x*x) := by
      rw [show s*(1-s)=(1-x*x)/4 by grind +ring]
      grind +ring
    have right : s*(1-s)*(s⁻¹+(1-s)⁻¹)=(s*s⁻¹)*(1-s)+s*((1-s)*(1-s)⁻¹) := by grind +ring
    rw [left,right,h1,h2]
    grind
  have sq : 0≤(x-1/4)*(x-1/4) := by
    by_cases e:0≤x-1/4
    · exact Rat.mul_nonneg e e
    · have hn:=Rat.mul_nonneg (show 0≤-(x-1/4) by grind) (show 0≤-(x-1/4) by grind)
      rwa [show -(x-1/4)*(-(x-1/4))=(x-1/4)*(x-1/4) by grind +ring] at hn
  have poly := Rat.mul_nonneg sq (show 0≤x+1/2 by grind)
  have second : 3/4 ≤ 4*x*x+(1/8)*x⁻¹ := by
    apply Rat.le_of_mul_le_mul_left (c:=x) _ hx
    have lhs : x*(4*x*x+1/8*x⁻¹) -x*(3/4) = 4*((x-1/4)*(x-1/4)*(x+1/2)) := by
      rw [show x*(4*x*x+1/8*x⁻¹)=4*x*x*x+(1/8)*(x*x⁻¹) by grind +ring,h3]
      grind +ring
    grind
  grind

def cost (s : Rat) : Rat :=
  reciprocal s + reciprocal (1-s) + (11/90)*reciprocal (s-1) +
  (1/8)*(reciprocal (2*s-1)+reciprocal (1-2*s))

theorem cost_floor {s : Rat} (hs : 0<s) (hcap : 30*s≤31) (hne : s≠1) (hhalf : 2*s≠1) :
    (19:Rat)/4 ≤ cost s := by
  by_cases e : s<1
  · by_cases f : 1<2*s
    · have low := low_aux s (2*s-1) hs e (by grind) rfl
      unfold cost reciprocal
      grind
    · have low := low_aux s (1-2*s) hs e (by grind) (by grind +ring)
      unfold cost reciprocal
      grind
  · have gp : 0<s-1 := by grind
    have hp : 0<2*s-1 := by grind
    have u := inv_antitone hs (show s≤31/30 by grind)
    have v := inv_antitone gp (show s-1≤1/30 by grind)
    have w := inv_antitone hp (show 2*s-1≤16/15 by grind)
    unfold cost reciprocal
    grind

end OMA.Angular


namespace OMA.Angular

def total : List Nat → (Nat→Rat) → Rat
  | [], _ => 0
  | i::L,F => F i+total L F

theorem total_congr {L : List Nat} {F G : Nat→Rat} (h : ∀ i∈L,F i=G i) :
    total L F=total L G := by
  induction L with
  | nil => rfl
  | cons i L ih => rw [total,total,h i (by simp),ih (fun j hj => h j (by simp [hj]))]

theorem total_le {L : List Nat} {F G : Nat→Rat} (h : ∀ i∈L,F i≤G i) :
    total L F≤total L G := by
  induction L with
  | nil => exact Rat.le_refl
  | cons i L ih =>
    have := ih (fun j hj => h j (by simp [hj]))
    have := h i (by simp)
    simp only [total]
    grind

theorem total_add (L : List Nat) (F G : Nat→Rat) :
    total L (fun i => F i+G i)=total L F+total L G := by
  induction L with
  | nil => simp [total] <;> grind
  | cons i L ih => simp only [total,ih];grind

theorem total_scale (L : List Nat) (c : Rat) (F : Nat→Rat) :
    total L (fun i => c*F i)=c*total L F := by
  induction L with
  | nil => simp [total] <;> grind
  | cons i L ih => simp only [total,ih];grind +ring

private theorem total_constant (L : List Nat) (c : Rat) :
    total L (fun _ => c)=(L.length : Rat)*c := by
  induction L with
  | nil => simp [total] <;> grind
  | cons i L ih => simp only [total,ih,List.length_cons];grind +ring

private theorem total_split (L : List Nat) (P : Nat→Bool) (F : Nat→Rat) :
    total L F=total (L.filter P) F+total (L.filter (fun i => !P i)) F := by
  induction L with
  | nil => simp [total] <;> grind
  | cons i L ih => cases e:P i <;> simp [total,e] <;> grind

def harmonic : Nat→Rat
  | 0 => 0
  | n+1 => harmonic n+((n+1:Nat):Rat)⁻¹

def Limited (g : Nat→Int) : Prop :=
  ∀ (L : List Nat), L.Nodup → ∀ z, (∀ i∈L,g i=z) → L.length≤2

theorem limited_project {f : Nat→Int} (hf : GeneralPosition f) {q : Nat} (hq : 0<q) (p : Int) :
    Limited (fun i => (q:Int)*f i-p*i) := fun _ hd _ h => two_of_constant hf hq hd h

theorem Limited.neg {g : Nat→Int} (h : Limited g) : Limited (fun i => -g i) :=
  fun L hd z hz => h L hd (-z) (fun i hi => by have e:=hz i hi; change -g i=z at e; omega)

theorem harmonic_cap {g : Nat→Int} (hg : Limited g) (N : Nat) (L : List Nat)
    (hd : L.Nodup) (bound : ∀ i∈L, g i≤N) :
    total L (fun i => reciprocal (g i : Rat))≤2*harmonic N := by
  induction N generalizing L with
  | zero =>
    have eq : total L (fun i => reciprocal (g i : Rat))=total L (fun _ => 0) := by
      apply total_congr
      intro i hi
      have b:=bound i hi
      have hr : (g i:Rat)≤0 := by exact_mod_cast b
      simp [reciprocal,show ¬(0:Rat)<g i by grind]
    rw [eq,total_constant]
    simp [harmonic]
  | succ N ih =>
    let P := fun i => decide (g i=(N+1:Nat))
    let F := fun i => reciprocal (g i:Rat)
    have hit (i) (hi : i∈L.filter P) : g i=(N+1:Nat) :=
      of_decide_eq_true (List.mem_filter.mp hi).2
    have le := hg _ (List.filter_sublist.nodup hd) _ hit
    have invpos : (0:Rat)<((N+1:Nat):Rat)⁻¹ := Rat.inv_pos.mpr (by exact_mod_cast Nat.succ_pos N)
    have cap₁ : total (L.filter P) F≤2*((N+1:Nat):Rat)⁻¹ := by
      rw [total_congr (G:=fun _ => ((N+1:Nat):Rat)⁻¹) (fun i hi => by
        dsimp [F];rw [hit i hi];change reciprocal ((N+1:Nat):Rat)=_;rw [reciprocal,if_pos (show (0:Rat)<(N+1:Nat) by exact_mod_cast Nat.succ_pos N)]),
        total_constant]
      apply Rat.mul_le_mul_of_nonneg_right (by exact_mod_cast le) (by grind)
    have cap₂ := ih (L.filter (fun i => !P i)) (List.filter_sublist.nodup hd) (by
      intro i hi
      obtain ⟨hm,hn⟩:=List.mem_filter.mp hi
      have := bound i hm
      have ne : g i≠(N+1:Nat) := by intro e;simp [P,e] at hn
      omega)
    have eq := total_split L P F
    change total L F≤2*harmonic (N+1)
    change total (L.filter (fun i => !P i)) F≤2*harmonic N at cap₂
    rw [eq,harmonic]
    grind

theorem reciprocal_scale {t : Rat} (ht : 0<t) (x : Rat) :
    reciprocal (t*x)=t⁻¹*reciprocal x := by
  by_cases hp : 0<x
  · simp only [reciprocal,if_pos hp,if_pos (Rat.mul_pos ht hp),Rat.inv_mul_rev]
    grind +ring
  · have h : ¬0<t*x := by
      intro e
      exact hp ((Rat.mul_pos_iff_of_pos_left ht).mp e)
    simp [reciprocal,hp,h]

end OMA.Angular


namespace OMA.Angular

private theorem total_append (A B : List Nat) (F : Nat→Rat) :
    total (A++B) F=total A F+total B F := by
  induction A with
  | nil => simp [total];grind
  | cons i A ih => simp only [List.cons_append,total,ih];grind

private theorem total_const (L : List Nat) (c : Rat) :
    total L (fun _ => c)=(L.length:Rat)*c := by
  induction L with
  | nil => simp [total]
  | cons i L ih => simp only [total,ih,List.length_cons];grind +ring

theorem harmonic_interval (B N : Nat) : harmonic (B+N)=harmonic B+
    total (List.range' (B+1) N) (fun i => (i:Rat)⁻¹) := by
  induction N with
  | zero => simp only [Nat.add_zero,List.range'_zero,total];grind
  | succ N ih =>
    rw [Nat.add_succ,harmonic,ih,List.range'_concat,total_append]
    simp only [Nat.one_mul,total]
    rw [show B+1+N=B+N+1 by omega]
    grind

private theorem interval_info {i B N : Nat} (h : i∈List.range' (B+1) N) : B<i ∧ i≤B+N := by
  obtain ⟨j,hj,e⟩ := List.mem_range'.mp h
  simp only [Nat.one_mul] at e
  omega

theorem harmonic_doubling (B : Nat) (hp : 0<B) :
    harmonic B+1/2 ≤ harmonic (2*B) ∧ harmonic (2*B) ≤ harmonic B+1 := by
  let L := List.range' (B+1) B
  have bp : (0:Rat)<B := by exact_mod_cast hp
  have bb : (0:Rat)<2*B := by grind
  have lower : total L (fun _ => (2*(B:Rat))⁻¹) ≤ total L (fun i => (i:Rat)⁻¹) := by
    apply total_le
    intro i hi
    have h := interval_info hi
    apply inv_antitone (by exact_mod_cast (by omega : 0<i))
    exact_mod_cast (by omega : i≤2*B)
  have upper : total L (fun i => (i:Rat)⁻¹) ≤ total L (fun _ => (B:Rat)⁻¹) := by
    apply total_le
    intro i hi
    have h := interval_info hi
    exact inv_antitone bp (by exact_mod_cast (by omega : B≤i))
  have le : L.length=B := List.length_range'
  rw [total_const,le] at lower upper
  rw [Rat.mul_inv_cancel _ (by grind : (B:Rat)≠0)] at upper
  have eq := Rat.mul_inv_cancel (2*(B:Rat)) (by grind)
  have half : (B:Rat)*(2*(B:Rat))⁻¹=1/2 := by grind +ring
  rw [half] at lower
  rw [show 2*B=B+B by omega,harmonic_interval]
  change harmonic B+1/2≤harmonic B+total L _ ∧ harmonic B+total L _≤harmonic B+1
  grind

theorem harmonic_grows (k : Nat) : (k:Rat)/2≤harmonic (2^k) := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have ⟨hl,_⟩:=harmonic_doubling (2^k) (Nat.pow_pos (by decide))
    rw [Nat.pow_succ,Nat.mul_comm] 
    grind

private theorem harmonic_le (k : Nat) : harmonic k≤k := by
  induction k with
  | zero => decide +kernel
  | succ k ih =>
    have h:=inv_antitone (show (0:Rat)<1 by decide)
      (show (1:Rat)≤(k+1:Nat) by exact_mod_cast (by omega : 1≤k+1))
    rw [harmonic]
    grind

private def raw (g : Nat→Int) (i : Nat) : Rat := reciprocal (g i:Rat)

private def P₁ (f : Nat→Nat) (i : Nat) : Int := f i
private def P₂ (f : Nat→Nat) (i : Nat) : Int := (i:Int)-f i
private def P₃ (f : Nat→Nat) (i : Nat) : Int := (f i:Int)-i
private def P₄ (f : Nat→Nat) (i : Nat) : Int := 2*(f i:Int)-i
private def P₅ (f : Nat→Nat) (i : Nat) : Int := (i:Int)-2*(f i:Int)

private def allCost (f : Nat→Nat) (i : Nat) : Rat :=
  raw (P₁ f) i+raw (P₂ f) i+(11/90)*raw (P₃ f) i+
    (1/8)*(raw (P₄ f) i+raw (P₅ f) i)

private theorem scaled_cost {i : Nat} (f : Nat→Nat) (hp : 0<i) :
    allCost f i=(i:Rat)⁻¹*cost ((f i:Rat)/i) := by
  let t : Rat := i
  let s := (f i:Rat)/t
  have h : 0<t := by dsimp [t]; exact_mod_cast hp
  have eq : t*s=(f i:Rat) := by
    dsimp [s];rw [Rat.mul_comm,Rat.div_mul_cancel (by grind)]
  have h₁ := reciprocal_scale h s
  have h₂ := reciprocal_scale h (1-s)
  have h₃ := reciprocal_scale h (s-1)
  have h₄ := reciprocal_scale h (2*s-1)
  have h₅ := reciprocal_scale h (1-2*s)
  rw [eq] at h₁
  rw [show t*(1-s)=t-f i by grind +ring] at h₂
  rw [show t*(s-1)=f i-t by grind +ring] at h₃
  rw [show t*(2*s-1)=2*f i-t by grind +ring] at h₄
  rw [show t*(1-2*s)=t-2*f i by grind +ring] at h₅
  change allCost f i=t⁻¹*cost s
  simp only [allCost,raw,P₁,P₂,P₃,P₄,P₅,Rat.intCast_sub,Rat.intCast_mul]
  change reciprocal (f i:Rat)+reciprocal (t-f i)+11/90*reciprocal ((f i:Rat)-t)+
    1/8*(reciprocal (2*(f i:Rat)-t)+reciprocal (t-2*(f i:Rat)))=_
  rw [h₁,h₂,h₃,h₄,h₅,cost]
  grind +ring

private theorem floor_at {i : Nat} (f : Nat→Nat) (hp : 0<i) (fp : 0<f i)
    (cap : 30*f i≤31*i) (ne : f i≠i) (half : 2*f i≠i) :
    19/4*(i:Rat)⁻¹≤allCost f i := by
  let t : Rat := i
  let s := (f i:Rat)/t
  have h : 0<t := by dsimp [t]; exact_mod_cast hp
  have fpos : (0:Rat)<(f i:Rat) := by exact_mod_cast fp
  have eq : s*t=(f i:Rat) := Rat.div_mul_cancel (by grind)
  have sp : 0<s := by
    apply (Rat.lt_div_iff h).mpr
    grind
  have le : 30*(f i:Rat)≤31*t := by dsimp [t];exact_mod_cast cap
  have cs : 30*s≤31 := by
    apply Rat.le_of_mul_le_mul_right (c:=t) _ h
    rw [Rat.mul_assoc,eq];exact le
  have sn : s≠1 := by
    intro hz;rw [hz,Rat.one_mul] at eq
    change (i:Rat)=(f i:Rat) at eq
    exact ne (by exact_mod_cast eq.symm)
  have sh : 2*s≠1 := by
    intro hz
    have hit : (2:Rat)*(f i)=t := by rw [←eq,←Rat.mul_assoc,hz,Rat.one_mul]
    change (2:Rat)*(f i:Rat)=(i:Rat) at hit
    exact half (by exact_mod_cast hit)
  have v:=Rat.mul_le_mul_of_nonneg_left (cost_floor sp cs sn sh) (show 0≤t⁻¹ by have:=Rat.inv_pos.mpr h;grind)
  rw [scaled_cost f hp]
  change 19/4*t⁻¹≤t⁻¹*cost s
  grind +ring

private theorem projections {f : Nat→Nat} (hf : GeneralPosition (fun i => (f i:Int))) :
    Limited (P₁ f) ∧ Limited (P₂ f) ∧ Limited (P₃ f) ∧ Limited (P₄ f) ∧ Limited (P₅ f) := by
  have a : Limited (P₁ f) := by change Limited (fun i => (f i:Int));simpa using limited_project hf (q:=1) (by decide) 0
  have b : Limited (P₃ f) := by change Limited (fun i => (f i:Int)-i);simpa using limited_project hf (q:=1) (by decide) 1
  have c : Limited (P₄ f) := by change Limited (fun i => 2*(f i:Int)-i);simpa using limited_project hf (q:=2) (by decide) 1
  exact ⟨a,by change Limited (fun i => (i:Int)-f i);simpa [P₃,Int.neg_sub] using b.neg,b,c,by change Limited (fun i => (i:Int)-2*(f i:Int));simpa [P₄,Int.neg_sub] using c.neg⟩

theorem finite_harmonic_bound {f : Nat→Nat} (hf : GeneralPosition (fun i => (f i:Int)))
    (B N : Nat) (hyp : ∀ i, B<i → i≤B+N → 0<f i ∧ 30*f i≤31*i ∧ f i≠i ∧ 2*f i≠i) :
    (19:Rat)/4*(harmonic (B+N)-harmonic B)≤427/90*harmonic (2*(B+N)) := by
  let L := List.range' (B+1) N
  let M := 2*(B+N)
  have hd : L.Nodup := List.nodup_range' ..
  have hh (i : Nat) (hi : i∈L) := hyp i (interval_info hi).1 (interval_info hi).2
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := projections hf
  have bounds (i : Nat) (hi : i∈L) :
      P₁ f i≤M ∧ P₂ f i≤M ∧ P₃ f i≤M ∧ P₄ f i≤M ∧ P₅ f i≤M := by
    have ⟨_,hc,_,_⟩:=hh i hi
    have ⟨_,hi'⟩:=interval_info hi
    dsimp [M,P₁,P₂,P₃,P₄,P₅]
    omega
  have v₁ := harmonic_cap h₁ M L hd (fun i h => (bounds i h).1)
  have v₂ := harmonic_cap h₂ M L hd (fun i h => (bounds i h).2.1)
  have v₃ := harmonic_cap h₃ M L hd (fun i h => (bounds i h).2.2.1)
  have v₄ := harmonic_cap h₄ M L hd (fun i h => (bounds i h).2.2.2.1)
  have v₅ := harmonic_cap h₅ M L hd (fun i h => (bounds i h).2.2.2.2)
  change total L (raw (P₁ f))≤_ at v₁
  change total L (raw (P₂ f))≤_ at v₂
  change total L (raw (P₃ f))≤_ at v₃
  change total L (raw (P₄ f))≤_ at v₄
  change total L (raw (P₅ f))≤_ at v₅
  have lower := total_le (F:=fun i => 19/4*(i:Rat)⁻¹) (G:=allCost f) (L:=L) (by
    intro i hi
    obtain ⟨hp,cap,ne,half⟩:=hh i hi
    exact floor_at f (by have := (interval_info hi).1; omega) hp cap ne half)
  rw [total_scale] at lower
  have costeq : total L (allCost f) = total L (raw (P₁ f))+total L (raw (P₂ f))+
      (11/90)*total L (raw (P₃ f))+(1/8)*(total L (raw (P₄ f))+total L (raw (P₅ f))) := by
    change total L (fun i => raw (P₁ f) i+raw (P₂ f) i+(11/90)*raw (P₃ f) i+(1/8)*(raw (P₄ f) i+raw (P₅ f) i))=_
    simp only [total_add,total_scale]
  rw [costeq] at lower
  have HE := harmonic_interval B N
  change harmonic (B+N)=harmonic B+total L _ at HE
  change _ ≤427/90*harmonic M
  grind

private theorem Limited.eventually_ne {g : Nat→Int} (hg : Limited g) :
    ∃ B : Nat, ∀ i, B<i → g i≠0 := by
  apply Classical.byContradiction
  intro no
  have later (B : Nat) : ∃ i, B<i ∧ g i=0 := by
    apply Classical.byContradiction
    intro fail
    exact no ⟨B,fun i hi h => fail ⟨i,hi,h⟩⟩
  obtain ⟨i,_,hi⟩ := later 0
  obtain ⟨j,hij,hj⟩ := later i
  obtain ⟨k,hjk,hk⟩ := later j
  have h := hg [i,j,k] (by simp;omega) 0 (by
    intro x hx
    rcases (by simpa using hx : x=i ∨ x=j ∨ x=k) with rfl|rfl|rfl <;> assumption)
  simp at h

private theorem incompatible (b x y z : Rat) (bp : 0≤b)
    (bound : 19/4*(x-y)≤427/90*z) (dh : z≤x+1)
    (small : y≤b) (big : 2000*(b+1)/2≤x) : False := by grind

/-- Every nonnegative integer graph in general position has arbitrarily late
indices above the line y=31x/30. -/
theorem above_31_30 {f : Nat→Nat} (hf : GeneralPosition (fun i => (f i:Int))) (cut : Nat) :
    ∃ i, cut≤i ∧ 31*i<30*f i := by
  apply Classical.byContradiction
  intro fail
  have upper (i : Nat) (hi : cut≤i) : 30*f i≤31*i := by
    apply Nat.le_of_not_gt
    intro bad
    exact fail ⟨i,hi,bad⟩
  obtain ⟨h₁,_,h₃,h₄,_⟩ := projections hf
  obtain ⟨b₁,b1⟩ := h₁.eventually_ne
  obtain ⟨b₃,b3⟩ := h₃.eventually_ne
  obtain ⟨b₄,b4⟩ := h₄.eventually_ne
  let B := cut+b₁+b₃+b₄
  let k := 2000*(B+1)
  let X := 2^k
  have hX : B<X := by
    have : k<2^k := Nat.lt_two_pow_self
    dsimp [X,k] at *;omega
  have bn : B+(X-B)=X := by omega
  have bound := finite_harmonic_bound hf B (X-B) (by
    intro i hi _
    have h1:= b1 i (by dsimp [B] at hi; omega)
    have h3:= b3 i (by dsimp [B] at hi; omega)
    have h4:= b4 i (by dsimp [B] at hi; omega)
    have hu:= upper i (by dsimp [B] at hi; omega)
    dsimp [P₁,P₃,P₄] at h1 h3 h4
    omega)
  rw [bn] at bound
  have hd := (harmonic_doubling X (by omega)).2
  have hb := harmonic_le B
  have big := harmonic_grows k
  change (k:Rat)/2≤harmonic X at big
  have eq : (k:Rat)=2000*((B:Rat)+1) := by change ((2000*(B+1):Nat):Rat)=_;rw [Rat.natCast_mul,Rat.natCast_add];rfl
  rw [eq] at big
  exact incompatible B _ _ _ (by exact_mod_cast Nat.zero_le B) bound hd hb big

end OMA.Angular


namespace OMA.Angular

private def prefixMax (f : Nat→Nat) : Nat→Nat
  | 0 => 0
  | n+1 => max (f n) (prefixMax f n)

private theorem prior_le (f : Nat→Nat) {i n : Nat} (lt : i<n) : f i≤prefixMax f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases e:i=n
    · rw [e,prefixMax];exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_right _ _)

/-- At a new column, a height above every earlier secant always exists. -/
theorem admissible_exists (f : Nat→Nat) (n : Nat) : ∃ m : Nat,
    ∀ j, j<n → ∀ i, i<j →
      ((f j:Int)-f i)*((n:Int)-j) ≠ ((m:Int)-f j)*((j:Int)-i) := by
  let b:=prefixMax f n
  let m:=b*n+b+1
  refine ⟨m,?_⟩
  intro j hj i hi bad
  have hjb:=prior_le f hj
  change f j≤b at hjb
  have left := Int.mul_le_mul_of_nonneg_right
    (show (f j:Int)-f i≤b by omega) (show 0≤(n:Int)-j by omega)
  have left' := Int.mul_le_mul_of_nonneg_left
    (show (n:Int)-j≤n by omega) (show (0:Int)≤b by omega)
  have mval : (m:Int)=(b:Int)*n+b+1 := by dsimp [m]
  have right := Int.mul_le_mul_of_nonneg_left (show (1:Int)≤(j:Int)-i by omega)
     (show 0≤(m:Int)-f j by
       have z:=Int.mul_nonneg (show (0:Int)≤b by omega) (show (0:Int)≤n by omega)
       omega)
  rw [Int.mul_one] at right
  omega

/-- This interface is satisfied by the Mathlib infimum on Nat as soon as
the admissible set is nonempty. -/
theorem recursion_growth (f : Nat→Nat) (pick : (Nat→Prop)→Nat)
    (pick_mem : ∀ P : Nat→Prop, (∃ m,P m) → P (pick P))
    (recurrence : ∀ n, f n=pick (fun m => ∀ j, j<n → ∀ i, i<j →
      ((f j:Int)-f i)*((n:Int)-j) ≠ ((m:Int)-f j)*((j:Int)-i))) (N : Nat) :
    ∃ i, N≤i ∧ 31*i<30*f i := by
  apply above_31_30 _ N
  apply of_no_collinear
  intro i j n hi hj
  have hm:=pick_mem _ (admissible_exists f n)
  rw [←recurrence n] at hm
  exact hm j hj i hi

end OMA.Angular


namespace OMA.Angular

private theorem least_witness (P : Nat→Prop) {k : Nat} (hk : P k) :
    ∃ m, P m ∧ ∀ j, j<m → ¬P j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : ∃ j, j<k ∧ P j
    · obtain ⟨j,hj,hP⟩ := h
      exact ih j hj hP
    · exact ⟨k,hk, fun j hj hP => h ⟨j,hj,hP⟩⟩

/-- Infimum of a set of natural numbers, including Nat's conventional
empty-set value zero. -/
noncomputable def least (P : Nat→Prop) : Nat := by
  classical
  exact if h : ∃ n,P n then (least_witness P h.choose_spec).choose else 0

theorem least_spec (P : Nat→Prop) (h : ∃n,P n) : P (least P) ∧ ∀ j, j<least P → ¬P j := by
  classical
  simp only [least,dif_pos h]
  exact (least_witness P h.choose_spec).choose_spec

/-- A236266, selecting the least nonnegative admissible height at each index.
This is the official recursion with the natural-set infimum implemented in core. -/
noncomputable def greedy (n : Nat) : Nat :=
  least (fun m => ∀ j (_hj : j<n), ∀ i (_hi : i<j),
    ((greedy j:Int)-greedy i)*((n:Int)-j) ≠ ((m:Int)-greedy j)*((j:Int)-i))
termination_by n
decreasing_by all_goals omega

theorem greedy_above (cut : Nat) : ∃ i, cut≤i ∧ 31*i<30*greedy i := by
  apply recursion_growth greedy least (fun P h => (least_spec P h).1) _ cut
  intro n
  rw [greedy]

end OMA.Angular
