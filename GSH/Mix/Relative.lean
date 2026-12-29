module

public import GSH.Mix.GuardGrid

@[expose] public section

/-!
Invariance on an actual earlier shift. The candidate shift can be
arbitrarily farther into the future. All translation hypotheses
come from pure letters before the actual earlier contact and its
right collar. No assumption is made about the tile at the break.
-/

set_option autoImplicit false
namespace GSH.Mix.Mixed.Line
open GSH.Mix.Period GSH.Mix.Tiles GSH.Mix.Carry GSH.Mix.Shift

variable {A T I : Type} {a : Line}
    {x p c J F r t d e Y : Int} {i : Nat}
    {f g : Nat → Int} {α β : Int}

/-- The wide earlier translation statement also includes the
unshifted case by taking F=0. -/
structure Translates (a : Line) (p F : Int) : Prop where
  same : ∀ x, p-a.H≤x → x≤p+a.K+5*a.H →
    a.grid (x+F)=(a.grid x).move F

theorem unshifted (a : Line) (p : Int) : a.Translates p 0 := by
  constructor
  intro x _ _
  simp [Tile.move]

theorem shifted {w h : Int → A} {l q k : Int}
    (keys : Tiles.Keys w a.signals k) (pure : Same l r w h)
    (per : Periodic q h) (pq : 0<q) (small : q<k)
    (lead : a.action.lead≤k) (space : 10000*a.P≤k)
    (start : l≤p+a.H) (placement : p+e*a.S≤c)
    (right : c+100*k≤r) (advance : 0≤e*a.S) :
    a.Translates p (e*a.S) := by
  constructor
  intro x lo hi
  unfold K H at hi
  exact a.action.deep keys pure per pq small a.delay lead space
    start placement right advance a.o x lo (by change x≤p+10000*a.P+50*a.P;omega)

theorem Translates.angle (h : a.Translates p F) (lo : p-a.H≤x) (hi : x≤p+a.K+5*a.H) :
    a.t (x+F)=a.t x ∧ a.rem (x+F)=a.rem x ∧ a.s (x+F)=a.s x+F :=
  a.good.angle_move a.pos (h.same _ lo hi)

theorem Translates.central (h : a.Translates p F) :
    a.t (p+F)=a.t p ∧ a.t (a.j p+F)=a.t (a.j p) ∧ a.s (p+F)=a.s p+F := by
  have pp := a.positive
  have range := a.j_range p
  unfold K H at range
  obtain ⟨a₁,_,a₃⟩ := h.angle (x:=p) (by unfold H;omega) (by unfold K H;omega)
  exact ⟨a₁,(h.angle (x:=a.j p) (by unfold H;omega)
    (by unfold K H;omega)).1,a₃⟩

/-- The physical direction gate fired, and its angular reading uses
the very same earlier lift as the true competing candidate. -/
structure Test (a : Line) (p c t e r d Y : Int) : Prop where
  scale : a.K+3*a.H≤Y
  long : 1000*Y<a.S
  near : -(300*Y)≤r-a.j p-t*a.S ∧ r-a.j p-t*a.S≤300*Y
  ordered : e<t
  rounded : Rounding.Near a.S (r-c) d

namespace Contact
variable (u : a.Contact p c F f g α β)
include u

theorem distance_to_j :
    -(a.K+3*a.H)≤a.j p+F-c ∧ a.j p+F-c≤a.K+3*a.H := by
  have pp := a.positive
  have h := a.j_range p
  have b := u.distance
  have := u.placement
  unfold K H at *
  omega

theorem identify (z : a.Test p c t e r d Y) (lift : F=e*a.S) :
    d=t-e ∧ 0<d ∧ a.S<2*(r-c) ∧
    -(500*Y)≤r-c-d*a.S ∧ r-c-d*a.S≤500*Y := by
  have pp := a.positive
  have long := z.long
  have wide := z.scale
  have h := u.distance_to_j
  rw [lift] at h
  have py : 0<Y := by unfold K H at wide;omega
  obtain ⟨exact,h₁,h₂,h₃⟩ :=
    Rounding.relative_lift z.near h (by omega) z.ordered
  have eq := z.rounded.identify (by omega) exact
  rw [eq,Int.sub_mul] at *
  have := z.ordered
  omega

theorem actual_earlier (z : a.Test p c t e r d Y)
    (lift : F=e*a.S) (same : a.Translates p F) (hi : i<a.m) :
    Close (a.c.b i) (a.terms p (t*a.S) i)
      (f i+(g i+a.digits (a.δ' (a.probe c (val a.c g a.m) β) (d*a.S)) i))
      (2*budget a.c a.m) := by
  have eq := (u.identify z lift).1
  exact u.earlier same.central.1 same.central.2.1
    (by rw [eq,Int.sub_mul,lift]) hi

/-- Every successful foreign test at an earlier mismatch forces
the unilateral rejection, regardless of the number of address digits. -/
theorem foreign {R : Int} {h : T} (addr : Guards.Array T I)
    (idx : I → Nat) (slots : ∀ j, idx j<a.m ∧ a.c.b (idx j)=addr.order)
    (z : a.Test p c t e r d Y) (lift : F=e*a.S) (same : a.Translates p F)
    (width : 2*budget a.c a.m+R≤addr.radius)
    (arm : addr.alternatives h (fun j => f (idx j)))
    (passed : ∀ j, Guards.NearSet addr.order R addr.V (a.terms p (t*a.S) (idx j))) :
    addr.reject h (fun j => g (idx j)+
      a.digits (a.δ' (a.probe c (val a.c g a.m) β) (d*a.S)) (idx j)) := by
  refine addr.rejects_foreign arm width ?_ passed
  intro j
  have e₁ := u.actual_earlier z lift same (slots j).1
  rwa [(slots j).2] at e₁

theorem cancelled {R U : Int} (hi : i<a.m)
    (z : a.Test p c t e r d Y) (lift : F=e*a.S) (same : a.Translates p F)
    (width : 2*budget a.c a.m+R≤U)
    (left : f i=0) (pressed : Close (a.c.b i) (a.terms p (t*a.S) i) 0 R) :
    Close (a.c.b i)
      (g i+a.digits (a.δ' (a.probe c (val a.c g a.m) β) (d*a.S)) i) 0 U := by
  have h := u.actual_earlier z lift same hi
  rw [left] at h
  exact Guards.native_zero h pressed width

theorem near_look {x b : Int} (near : 50*(x-b)<a.P ∧ 50*(b-x)<a.P)
    (nom : 0≤b-p ∧ 100*(b-p)<a.P) (small : 100*(c-p-F)<a.P) :
    10*(x+F-c)<a.P ∧ 10*(c-(x+F))<a.P ∧
      p-a.H≤x ∧ x≤p+a.K+5*a.H := by
  have := a.positive
  have := u.distance
  have := u.placement
  unfold K H
  omega

/-- The noncancelled relative code recovers the position used by
the right. The recovered point is suffix-readable and has exactly
the mathematical scalar and residual signal, even if it precedes c. -/
theorem noncancelled {B : Addresses.Book T} {m : T → Int} {b : Int} {tag : T}
    {src : Option T} {x v center : Int}
    (z : a.Test p c t e r d Y) (lift : F=e*a.S) (same : a.Translates p F)
    (later : Guards.Proposal B m t tag b) (earlier : Guards.Origin B m e src)
    (ne : some tag≠src) (place : x=v-t*a.S-b)
    (near : 50*(x-center)<a.P ∧ 50*(center-x)<a.P)
    (nom : 0≤center-p ∧ 100*(center-p)<a.P) (small : 100*(c-p-F)<a.P) :
    let y := v-d*a.S-d%m tag
    B.decode d tag src ∧ y=x+F ∧ 10*(y-c)<a.P ∧ 10*(c-y)<a.P ∧
      a.t y=a.t x ∧ a.rem y=a.rem x ∧
      ∃ used : List Int, (∀ i, i ∈ used → c≤i) ∧
        a.grid y=a.action.run a.o used y := by
  have eq := (u.identify z lift).1
  obtain ⟨decode,truePlace⟩ :=
    Guards.decoded_start (c:=v) (S:=a.S) later earlier ne eq
  rw [←place,←lift] at truePlace
  obtain ⟨n₁,n₂,l,h⟩ := u.near_look near nom small
  obtain ⟨ang,rem,_⟩ := same.angle l h
  dsimp
  rw [truePlace]
  refine ⟨decode,rfl,n₁,n₂,ang,rem,?_⟩
  exact a.action.from_cut a.delay a.ordered (by
    change c-a.P≤x+F
    have := a.positive
    omega)

end Contact
end GSH.Mix.Mixed.Line
