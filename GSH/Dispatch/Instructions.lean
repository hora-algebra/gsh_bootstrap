module

public import GSH.Dispatch.Clearance

@[expose] public section

/-!
The high-only part of the data in §§19.6, 21 and 24.3.
The map of all displacement requests is made at once. Its
value at any spare index is independent of the angular choice.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec Beacon
open scoped Classical
noncomputable section
variable {I M V : Type} {A : GSH.Recall.Line} {p : Param} {P : GSH.Recall.Path A}
    {U : Tables p} {n : Nat} {D : Ports U n} {θ : Bool}
    {q i a k δ g : Nat} {C : Catalog p} {B : Control.Book I}
    {length : Nat} {W : GSH.Recall.Intervals length} {post : Option Nat}

structure Lists (p : Param) where
  ranges : Beacon.Range p
  back : Back p → Prop
  ahead : Ahead p → Prop
  old : Int → Prop
  new : Int → Prop
  limited : ranges.Limited
  past : Mix.Small old p.B
  future : Mix.Small new p.B

structure Instructions (D : Ports U n) (M V : Type) where
  call : Call p M V
  requests : Fin n → D.Request

namespace Instructions
variable (J : Instructions D M V) (L : Lists p)

def shows (x b : Int) (s : Fin n) (marker : Int → Prop) (c : Int) :=
  L.ranges.left U c ∧ L.ranges.right U c ∧
  D.West x c L.back s (J.requests s).prior ∧
  D.East b c L.ahead marker s (J.requests s).future ∧
  D.predicts (J.requests s) c L.old L.new

structure Ready (x b : Int) : Prop where
  left : L.ranges.openTest U x J.call.1.x
  right : L.ranges.closeTest U b J.call.1.data.Z J.call.1.data.z
  first : ∀ s, (J.requests s).prior.2=s
  last : ∀ s, (J.requests s).future.2=s
  seen : ∀ s m c, D.placed (J.requests s) m c → J.shows L x b s m c

structure For (P : GSH.Recall.Path A) (δ i q a : Nat) (post : Option Nat)
    (θ : Bool) (x y : V) (action : HAction p M V) : Prop where
  orders : J.Ready L (P.time i) a
  names : optionsOK P δ q a post J.call.1.data.options
  angle : J.call.2=θ
  input : J.call.1.claim=x
  output : J.call.1.data.y=y
  carries : J.call.1.data.action=action

end Instructions

theorem Chosen.issue (sel : Chosen C U P B W δ k i q post)
    (bounds : Ranks p δ g) (metric : A.Measured δ g)
    (wide : p.L.d+100≤p.L.H) (start : Window A δ (P.time i) a)
    (D : Ports U n) (L : Lists p) (θ : Bool) (x y : V) (action : HAction p M V) :
    ∃ J : Instructions D M V, J.For L P δ i q a post θ x y action := by
  obtain ⟨names,h⟩ := sel.fields bounds metric wide start
  obtain ⟨b,Z,z,op,cl,f,e⟩ :=
    D.program L.ranges L.limited (P.time i) a L.back L.ahead L.past L.future
  exact ⟨⟨(⟨b,x,⟨Z,z,y,names,action⟩⟩,θ),f⟩,
    ⟨op,cl,fun s => (e s).1,fun s => (e s).2.1,fun s => (e s).2.2⟩,h,rfl,rfl,rfl,rfl⟩

end
end GSH.Dispatch
