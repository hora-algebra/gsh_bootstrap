module

public import GSH.Mix.ReadVeto

@[expose] public section

/-!
The guard block of §§16.1–16.7. An entire small necklace with a
specified phase digit and a comparison slot for each pair of right
projections. Projection slots are prescribed only on the two corresponding
projections. Every right and left value used to read a candidate is
certified by the actual earlier or terminal arm hypotheses.
-/

set_option autoImplicit false
namespace GSH.Mix.Mixed.Line
open GSH.Mix.Carry GSH.Mix.Shift GSH.Mix.Guards GSH.Mix.Addresses

variable {P T I : Type} {a : Line}
    {p c F J α β r t e Y d b w k : Int} {x y : Nat → Int}
    {B : Book T} {m : T → Int} {tag : T} {src : Option T}

structure Guard (a : Line) (P T I : Type) where
  R : Int
  U : Int
  pos : 0<U
  coarse : budget a.c a.m≤R
  tolerance : R≤U
  spare : 2*budget a.c a.m+R≤U
  order : Int
  large : 100*U<order
  o : Nat
  orient : o<a.m
  orientOrder : a.c.b o=order
  q : Nat
  phase : q<a.m
  phaseWide : 1000*U<a.c.b q
  addr : Guards.Array T I
  wide : U≤addr.radius
  index : I → Nat
  addrSlots : ∀ i, index i<a.m ∧ a.c.b (index i)=addr.order
  compare : P × P → Nat
  valid : ∀ j, compare j<a.m ∧ a.c.b (compare j)=order

namespace Guard
variable (A : Guard a P T I)

/-- A comparison digit is unused when both projections are equal. -/
noncomputable def expected (h : P) (j : P × P) : Option Int := by
  classical
  exact if j.1=j.2 then none else
    if h=j.1 then some 0 else if h=j.2 then some (20*A.U) else none

theorem apart (h h' : P) (ne : h≠h') :
    A.expected h (h,h')=some 0 ∧ A.expected h' (h,h')=some (20*A.U) := by
  classical
  simp [expected,ne,Ne.symm ne]

/-- Native positive left zeros. The supplied orientation contribution
must be the actual signed value of this positive left. -/
def Positive (x : Nat → Int) (ori : Int) :=
  x A.o=ori ∧ x A.q=0 ∧ (∀ i, x (A.index i)=0) ∧
    ∀ j, x (A.compare j)=0

def ForeignRight (y : Nat → Int) (h : P) :=
  y A.o=20*A.U ∧ (∀ i, A.addr.V (y (A.index i))) ∧
    ∀ j v, A.expected h j=some v → y (A.compare j)=v

def Foreign (p J ori : Int) (h : P) :=
  Close A.order (a.terms p J A.o-ori) (20*A.U) A.R ∧
    (∀ i, NearSet A.addr.order A.R A.addr.V (a.terms p J (A.index i))) ∧
    ∀ j v, A.expected h j=some v →
      Close A.order (a.terms p J (A.compare j)) v A.R

def Native (p J ori : Int) :=
  Close A.order (a.terms p J A.o-ori) 0 A.R ∧
  Close (a.c.b A.q) (a.terms p J A.q) 0 A.R

theorem disjoint {s : Int} {h : P}
    (n : A.Native p J s) (f : A.Foreign p J s h) : False :=
  Guards.separate A.pos A.large A.tolerance n.1 f.1

theorem projection {s : Int} {h h' : P}
    (f : A.Foreign p J s h) (g : A.Foreign p J s h') : h=h' :=
  projection_unique A.expected _ A.pos A.large A.tolerance
    (fun h h' ne => ⟨(h,h'),.inl (A.apart _ _ ne)⟩)
    h h' f.2.2 g.2.2

theorem orientation {s : Int} (u : a.Contact p c J x y α β)
    (left : A.Positive x s) :
    Close A.order (a.terms p J A.o-s) (y A.o) A.R := by
  have rule := (u.terminal A.orient).mono A.coarse
  rwa [left.1,A.orientOrder] at rule

theorem foreign_terminal {s : Int} {h : P}
    (u : a.Contact p c J x y α β)
    (left : A.Positive x s) (right : A.ForeignRight y h) :
    ¬A.Native p J s ∧ ∀ out, A.Foreign p J s out ↔ out=h := by
  have real : A.Foreign p J s h := by
    refine ⟨by rw [←right.1];exact A.orientation u left,?_,?_⟩
    · intro i
      obtain ⟨hi,eq⟩ := A.addrSlots i
      have near := (u.terminal hi).mono A.coarse
      rw [left.2.2.1 i,Int.sub_zero,eq] at near
      exact ⟨y (A.index i),right.2.1 i,near⟩
    · intro j v demand
      obtain ⟨hi,eq⟩ := A.valid j
      have near := (u.terminal hi).mono A.coarse
      rwa [left.2.2.2 j,Int.sub_zero,eq,right.2.2 j v demand] at near
  exact ⟨fun n => A.disjoint n real,
    fun out => ⟨fun g => A.projection g real,fun e => e.symm ▸ real⟩⟩

theorem native_terminal {s : Int} (u : a.Contact p c J x y α β)
    (left : A.Positive x s) (native : y A.o=0) (different : y A.q=0) :
    A.Native p J s ∧ ∀ h, ¬A.Foreign p J s h := by
  have orient := A.orientation u left
  rw [native] at orient
  have phase := (u.terminal A.phase).mono A.coarse
  rw [left.2.1,Int.sub_zero,different] at phase
  exact ⟨⟨orient,phase⟩, fun _ f => A.disjoint ⟨orient,phase⟩ f⟩

/-- Even before testing the terminal phase, a deep candidate on this
same lift must be native. -/
theorem deep {s : Int} (u : a.Contact p c J x y α β)
    (left : A.Positive x s) (native : y A.o=0) :
    ∀ h, ¬A.Foreign p J s h := by
  have orient := A.orientation u left
  rw [native] at orient
  exact fun _ f => Guards.separate A.pos A.large A.tolerance orient f.1

/-- Definitions of the first and last address vetoes at an unshifted
extra receiver. Their arguments are the actual *right* digits. -/
def reject (y : Nat → Int) (β c d : Int) (h : T) :=
  A.addr.reject h (fun j => y (A.index j)+
    a.digits (a.δ' (a.probe c (val a.c y a.m) β) (d*a.S)) (A.index j))

def cancel (y : Nat → Int) (β c d : Int) :=
  Close (a.c.b A.q)
    (y A.q+a.digits (a.δ' (a.probe c (val a.c y a.m) β) (d*a.S)) A.q) 0 A.U

theorem earlier_foreign {s : Int} {h : T} {out : P}
    (u : a.Contact p c F x y α β)
    (z : a.Test p c t e r d Y) (lift : F=e*a.S) (same : a.Translates p F)
    (mismatch : A.addr.alternatives h (fun j => x (A.index j)))
    (fk : A.Foreign p (t*a.S) s out) :
    A.reject y β c d h :=
  u.foreign A.addr A.index A.addrSlots z lift same
    (Int.le_trans A.spare A.wide) mismatch fk.2.1

theorem earlier_native {s : Int} {O : Type} {P₀ : Int → O} {out : O}
    {cuts : T → Int → Prop}
    (u : a.Contact p c F x y α β)
    (z : a.Test p c t e r d Y) (lift : F=e*a.S) (same : a.Translates p F)
    (padding : a.Padding) (small : 100*(c-p-F)<a.P)
    (later : Proposal B m t tag b) (earlier : Origin B m e src)
    (ifSame : some tag=src → x A.q=0)
    (inList : cuts tag k) (place : w=k-t*a.S-b)
    (near : a.NearCenter (a.center p) w)
    (nk : A.Native p (t*a.S) s)
    (matchP : P₀ (a.t w)=P₀ (a.t p)) (mismatch : P₀ (a.t p)=out) :
    (Close B.order d 0 0 ∧ A.cancel y β c d) ∨
      (¬Close B.order d 0 0 ∧ a.Inspection B m cuts c d (fun w => P₀ (a.t w)) out) := by
  have eq := (u.identify z lift).1
  rcases relative_decode B m b later earlier with ⟨id,zero⟩ | ⟨dec,_⟩
  · exact .inl ⟨eq.symm ▸ zero,u.cancelled A.phase z lift same A.spare (ifSame id) nk.2⟩
  · exact .inr ⟨eq.symm ▸ B.nonzero dec,
      u.inspection z lift same padding small later earlier dec.1 inList
        place near (fun _ _ e _ => congrArg P₀ e) (matchP.trans mismatch)⟩

end Guard
end GSH.Mix.Mixed.Line
