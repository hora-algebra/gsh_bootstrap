module

public import GSH.Mixed.Geom.PairedRest
public import GSH.Mixed.Geom.PairedEnds

@[expose] public section

set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Bidding
open Cold Tape PacketSpec GSH.Incidence GSH.Beacon
open GSH.Avoider GSH.Recall GSH.Mix.Residues
open scoped Classical
noncomputable section
variable {A M V H Y Aux : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {U : Tables p} {n b d L : Nat} {D : Ports U n}
    {w v : Journal A M (Record D M V b Aux) g.d} {i j r q z k : Nat}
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

variable {start' finish' : Nat}
    {W' : Timeline T R s C L (Record D M V b Aux)}

variable {B₀ : Panel K word T W.text} {B₁ : Panel K word' T W'.text}

open GSH.Relocation
namespace HighOrigin
variable (h : HighOrigin P₀ word data W start left right finish i)
    (other : HighOrigin P₀ word' data' W' start' left' right' finish' j)
    (see : TwinSuffix T K word word' right right' data data' W.text W'.text)
include h other see

theorem endMap
    (strict : ∀ a, PortRef.Known a L W.text → i≤a.output →
      ∃ a', a'.Known L W'.text ∧ MiddleShift a a' (K.coord word right) (K.coord word' right') ∧ j<a'.output) :
    EndMap L W.text W'.text i j (K.coord word right) (K.coord word' right') := by
  intro a known late
  obtain ⟨a',yes,move,lt⟩ := strict a known late
  refine ⟨a',yes,lt,move,?_⟩
  have pos : 0<L := by have := W.space.facts;omega
  obtain ⟨Z,wit,act,rfl⟩ := Panel.at_ref h.text h.fit pos known
  obtain ⟨Z',wit',act',rfl⟩ := Panel.at_ref other.text other.fit pos yes
  have eq : Z.stop + K.coord word' right'=Z'.stop + K.coord word right := move.output
  have rest : Z.rest=Z'.rest := by
    rcases h.postsite wit act late with east|one
    · obtain ⟨V,now,p⟩ := see.panels wit east
      have vg : V.frame.kind≠.passive := by rw [←p.bits];exact act
      rw [←now.unique_stop wit' vg act' (by have := p.stop;omega)]
      exact p.rest
    rcases other.postsite wit' act' (Nat.le_of_lt lt) with east|two
    · obtain ⟨V,now,p⟩ := see.symm.panels wit' east
      have vg : V.frame.kind≠.passive := by rw [←p.bits];exact act'
      rw [←now.unique_stop wit vg act (by have := p.stop;omega)]
      exact p.rest.symm
    exact one.remainder_of_trim two see.slide move.trim wit wit' see.data
  exact ⟨_,Z.output,by rw [rest];exact Z'.output⟩

end HighOrigin
end
end GSH.Mixed.Geom

