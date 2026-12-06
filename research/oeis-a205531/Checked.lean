import Std

/-! Finite certificates for the two polynomial conditions in Underwood's
4.X Selfridge conjecture at products of distinct primes. Coefficients are
listed in ascending order. All numerical theorems below reduce in the kernel. -/
namespace UnderwoodCertificate

def addP : List Int → List Int → List Int
  | [], b => b
  | a, [] => a
  | a::as, b::bs => (a+b)::addP as bs

def mulP : List Int → List Int → List Int
  | [], _ => []
  | a::as, b => addP (b.map (a*·)) (0::mulP as b)

def shiftedPow (g : Nat) : List Int := (List.range g).foldl (fun f _ => mulP [10,-1] f) [1]

def binPow (a e m : Nat) : Nat :=
  if h : e=0 then 1%m else
    let b := binPow a (e/2) m
    let sq := b*b%m
    if e%2=0 then sq else sq*a%m
termination_by e
decreasing_by omega

/-- Lucas certificate using a complete factorization of p-1. -/
def lucas (known : List Nat) (p a : Nat) (fs : List Nat) : Bool :=
  p≥2 && fs.all (fun f => known.contains f) && fs.prod=p-1 &&
    binPow a (p-1) p=1 &&
    fs.all (fun f => Nat.gcd ((binPow a ((p-1)/f) p+p-1)%p) p=1)

def primesOK (l : List (Nat × Nat × List Nat)) (known : List Nat) : Bool :=
  match l with
  | [] => true
  | (p,a,fs)::t => lucas known p a fs && primesOK t (p::known)

def roots (p g a : Nat) : List Nat :=
  (List.range g).map (fun i => binPow a i p)

def residueCover (p g a : Nat) : Bool :=
  let r := roots p g a
  r.eraseDups.length=g && r.all (fun x => binPow x g p=1)

def ys (p g a : Nat) : List Nat :=
  if p=2 then [0,1] else
    let u := 0::roots p g a
    (u.filter (fun x => u.contains ((10+p-x)%p))).map
      (fun x => ((x+p-(5%p))*((p+1)/2))%p)

/-- Pair (s,t) represents s+tX for X²=yX-1. -/
def quadMul (p y : Nat) (u v : Nat × Nat) : Nat × Nat :=
  let s := (u.1*v.1+p-(u.2*v.2%p))%p
  let t := (u.1*v.2+u.2*v.1+y*u.2*v.2)%p
  (s,t)

def quadPow (p y e : Nat) : Nat × Nat :=
  if h : e=0 then (1%p,0) else
    let u := quadPow p y (e/2)
    let v := quadMul p y u u
    if e%2=0 then v else quadMul p y v (2%p,1)
termination_by e
decreasing_by omega

def matchesPoly (p y n : Nat) : Bool :=
  quadPow p y (n+1) = ((5+2*y)%p,0)

def possible (p n : Nat) (res : List Nat) : Bool :=
  res.any (fun y => matchesPoly p y n && matchesPoly p ((p-y)%p) n)

structure Case where
  g : Nat
  m : Nat
  left : List Int
  right : List Int
  factors : List Nat
  generators : List (Nat × Nat)

def bezoutOK (c : Case) : Bool :=
  let f := addP [0,-1] ((List.replicate (c.g+1) 0)++[1])
  let h := addP [-10,1] (shiftedPow (c.g+1))
  let z := addP (mulP c.left f) (mulP c.right h)
  z.head?=some (.ofNat c.m) && z.tail.all (·=0)

def factorsOK (c : Case) (primes : List Nat) : Bool :=
  c.m>0 && c.factors.prod=c.m && c.factors.all (fun f => primes.contains f) &&
    c.factors.all (fun f => (f-1)%c.g != 0 || c.generators.any (fun v => v.1=f))

def prepared (c : Case) : List (Nat × List Nat) :=
  c.generators.map (fun (p,a) => (p,ys p c.g a))

def pairOK (g : Nat) (p q : Nat × List Nat) : Bool :=
  p.1≥q.1 || Nat.gcd (p.1-1) (q.1-1) != g ||
    !(possible p.1 (p.1*q.1) p.2 && possible q.1 (p.1*q.1) q.2)

def tableOK (c : Case) : Bool :=
  c.generators.all (fun (p,a) => residueCover p c.g a) &&
    (prepared c).all (fun p => (prepared c).all (pairOK c.g p))

end UnderwoodCertificate
