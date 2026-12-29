module

public import GSH.Language

@[expose] public section

/-!
The staged integer order needed for unit-scale local trials.
The tier for a 0-based index i is at i+1. Tier 0 supplies the
initial bounds and the A module only.
-/
set_option autoImplicit false
namespace GSH.High

structure Tier where
  rho : Int
  d : Int
  R : Int
  T : Int
  C : Int
  G : Int
  B : Int
  M : Int
  W : Int
  L : Int

structure Growth (a τ : Int) (k : Nat) (p q : Tier) : Prop where
  rho : 100*(p.M+a+10)<q.rho
  d : 1000*(q.rho+1)<q.d
  R : 100*((k^(20*q.d).toNat : Nat)*q.d+1000*q.d)<q.R
  T : 100*(q.R+τ*q.d+q.rho+p.M+1)<q.T
  C : q.C=q.T+2*(a+q.rho+1)
  G : 10000*(q.C+q.R+q.rho+p.M+τ*q.d+1)<q.G
  W : 100*q.G<q.W
  L : 100*(q.W+10)<q.L
  B : 1000*(q.W+q.L+q.G+q.R+1)<q.B
  M : q.M=q.B+q.L+100*q.R
  link : p.L ∣ q.T
  order : q.T ∣ q.L
  phase : ∀ u : Int, 0<u → u<q.d → u*τ ∣ q.T

structure Frame (n : Nat) (τ : Int) (k : Nat) where
  a : Int
  N : Int
  lev : Nat → Tier
  ap : 1≤a
  tp : 0<τ
  init : (lev 0).M=0 ∧ (lev 0).R=0 ∧ (lev 0).W=a ∧ 100*(a+10)<(lev 0).L
  growth : ∀ i, i<n → Growth a τ k (lev i) (lev (i+1))
  large : 1000*((lev n).M+(lev n).L+1)<N
  div : (lev n).L ∣ N

structure Family (n : Nat) where
  h : Fin n
  late : Bool
  deriving DecidableEq

variable {n k : Nat} {τ : Int} {A E : Type}

def Frame.band (F : Frame n τ k) (i : Family n) (x : Int) : Prop :=
  let q := F.lev (i.h.val+1)
  if i.late then 100*q.G<x ∧ x<q.W ∧ q.T ∣ x
  else q.T≤x ∧ x<q.T+F.a

abbrev Info (n : Nat) (E : Type) := Family n × E
abbrev Pair (n : Nat) (E : Type) := Option (Info n E × Info n E)


structure Layout (A E : Type) (n : Nat) (τ : Int) (k : Nat) extends Frame n τ k where
  Tag : Type
  info : Tag → Info n E
  cert : Tag → Word A
  L : Tag → Int → Prop
  R : Tag → Int → (Nat → Int) → Prop
  read : Int → Pair n E
  claim : Tag → Pair n E
  left : ∀ {t x}, L t x → toFrame.band (info t).1 x
  agree : ∀ {t x y v}, L t x → R t y v →
    0≤x+y ∧ x+y<N ∧ read (x+y)=claim t ∧
    ∀ i, (info t).1.h.val≤i → i<n → v i=(x+y)%(lev (i+1)).L-x
  cross : ∀ {t u x y v z ε}, t≠u → L t x → R u y v →
    -10≤ε → ε≤10 → 0≤z → z<N → z=(x+y+ε)%N →
    read z=some (info t,info u)
  cover : ∀ z, 0≤z → z<N → ∀ (i : Family n) (e : E) (w : Word A),
    (i.late=true → (w.length:Int)<(lev (i.h.val+1)).d) →
    ∃ t x y v, info t=(i,e) ∧ (i.late=true → cert t=w) ∧
        L t x ∧ R t y v ∧ x+y=z

def HasLayout (A E : Type) (n : Nat) (τ : Int) (k : Nat) :=
  (∃ l : List A, l.length=k ∧ ∀ a, a∈l) → Listed E → 0<n → 0<τ →
    Nonempty (Layout A E n τ k)
end GSH.High

