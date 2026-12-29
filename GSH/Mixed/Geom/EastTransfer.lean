module

public import GSH.Mixed.Geom.EastReading

@[expose] public section

/-! Comparing arbitrary true receiver completions. The list
and the entire class of apparent targets both translate.
Each arm can use its own absolute coordinates. -/
set_option autoImplicit false
namespace GSH.Bidding
open Mixed Mixed.Cold Mixed.Geom Geom.Tape Mixed.PacketSpec Incidence Beacon
open Avoider Recall Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j h r q z k : Nat}
    {a c : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
    {δ x y u v₀ x' y' : Int}
variable {t : Incidence.Program A M V D b Aux g.d} {l m : PortRef A M V D b Aux g.d}
variable {P Q : Line} {n₀ m₀ : Nat}
variable {source anchor length : Nat} {cut : Int} {vis : Int → Prop}
variable {miss : Nat → Prop}
variable {K : Geom.Control R} {P₀ : Pins K} {word : Word A}
  {data : Run A → Geom.Prior → Record D M V b Aux}
  {start left right finish θ : Nat}
  {W : Timeline T R s C L (Record D M V b Aux)}
variable {ok : Tape.WellFormed L t}
variable {t' : Incidence.Program A M V D b Aux g.d}
  {ok' : Tape.WellFormed L t'} {word' : Word A}
  {data' : Run A → Geom.Prior → Record D M V b Aux}
  {miss' : Nat → Prop} {source' anchor' left' right' : Nat}
  {a' c' m' : PortRef A M V D b Aux g.d}
  {u₀ : Panel K word T t} {u₁ : Panel K word' T t'}

namespace EastReading
variable (e : EastReading F K word word' data data' t t' right right')
include e


theorem move (seen : a.Known L t)
    (yes : (consult F K word data t right θ h).new a.output) :
    ∃ a', SeenAs L t t' ((K.coord word' right':Int)-K.coord word right) a a' ∧
      (consult F K word' data' t' right' θ h).new a'.output := by
  obtain ⟨a',r,q⟩ := e.strict_pair seen yes.1
  exact ⟨a',r,q,(e.within_iff yes.1 q r.moved _ _).mp yes.2⟩

theorem full (m' : PortRef A M V D b Aux g.d) (seen : m'.Known L t')
    (yes : (consult F K word' data' t' right' θ h).new m'.output) :
    ∃ m : PortRef A M V D b Aux g.d, m.Known L t ∧
      (consult F K word data t right θ h).new m.output ∧
      Moved ((K.coord word' right':Int)-K.coord word right) m m' := by
  obtain ⟨m,s,q⟩ := e.symm.move seen yes
  refine ⟨m,s.seen',q,?_⟩
  have r := s.moved.symm
  rwa [show -((K.coord word right:Int)-K.coord word' right')=
    (K.coord word' right':Int)-K.coord word right by omega] at r

theorem front {f : Ahead p} (seen : (consult F K word data t right θ h).fronts f) :
    (consult F K word' data' t' right' θ h).fronts
      (f.shift ((K.coord word' right':Int)-K.coord word right)) := by
  obtain ⟨a,k,u,rfl⟩ := seen
  obtain ⟨z,s,j⟩ := e.move k u
  exact ⟨z,s.seen',j,s.moved.ahead⟩

theorem event {f : D.Item} (seen : (consult F K word data t right θ h).onEast f) :
    (consult F K word' data' t' right' θ h).onEast
      (f.shift ((K.coord word' right':Int)-K.coord word right)) := by
  obtain ⟨a,c,⟨k,y,z⟩,⟨u,v⟩,checks,rfl⟩ := seen
  obtain ⟨a',f,u'⟩ := e.move k.ends.1 u
  obtain ⟨c',f',v'⟩ := e.move k.ends.2.1 v
  have pos : 0<L := by have := F.opening_size;omega
  exact ⟨a',c',⟨f.raw f' pos k,(e.within_iff u.1 u'.1 f.moved _ _).mp y,
    (e.within_iff v.1 v'.1 f'.moved _ _).mp z⟩,⟨u',v'⟩,
    f.check f' checks (e.full (θ:=θ) (h:=h)),f.moved.item f'.moved⟩

theorem fronts (θ h : Nat) (f : Ahead p) :
    (consult F K word data t right θ h).fronts f ↔
    (consult F K word' data' t' right' θ h).fronts
      (f.shift ((K.coord word' right':Int)-K.coord word right)) := by
  refine ⟨e.front,fun z => ?_⟩
  have see := e.symm.front z
  rwa [Ahead.shift_add,show (K.coord word' right':Int)-K.coord word right+
    ((K.coord word right:Int)-K.coord word' right')=0 by omega,Ahead.shift_zero] at see

theorem events (θ h : Nat) (f : D.Item) :
    (consult F K word data t right θ h).onEast f ↔
    (consult F K word' data' t' right' θ h).onEast
      (f.shift ((K.coord word' right':Int)-K.coord word right)) := by
  refine ⟨e.event,fun z => ?_⟩
  have see := e.symm.event z
  rwa [Ports.Item.shift_add,show (K.coord word' right':Int)-K.coord word right+
    ((K.coord word right:Int)-K.coord word' right')=0 by omega,Ports.Item.shift_zero] at see

end EastReading
end
end GSH.Bidding
