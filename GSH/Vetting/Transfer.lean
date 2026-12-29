module

public import GSH.Vetting.Questions

@[expose] public section

set_option autoImplicit false
namespace GSH.Vetting
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Mixed.PacketSpec Avoider Recall Incidence Beacon
open scoped Classical
noncomputable section

variable {A M V Aux E : Type} {T : Action A M V} {p : Param}
    {s : GSH.Sites.Scale} {g : RawScale} {R : Raw A g} {C : Code A M}
    {d L i j k a r q m h n b origin costs anchor : Nat}
    {U : Tables p} {D : Ports U n}
    {t u : Incidence.Program A M V D b Aux g.d}
    {l z w y e v l' z' e' w' : PortRef A M V D b Aux g.d}
    {F : Almanac T R s C L (Record D M V b Aux)}
    {S : Bidding.Screen t L} {miss : Nat → Prop} {δ x x' : Int}
    {B : GSH.Orbit.Lamp A} {Z : D.E.Coarse B.k}
open Bidding
open Mix.Residues

variable {W : Control R} {pin : Pins W}
    {word word' : Word A} {o o' : Run A → Geom.Prior → Record D M V b Aux}
    {θ a' b₀ b' i' j' start finish start' finish' : Nat}
    {P₀ : Panel W word T t} {P₁ : Panel W word' T u} {pt : WellFormed L t} {pu : WellFormed L u}

theorem transfer (fin : F.Final)
    (prev : Assessed F pin word o t i start a b₀ finish θ)
    (post : Assessed F pin word' o' u j start' a' b' finish' θ)
    (twin : TwinSuffix T W word word' b₀ b' o o' t u)
    (clear : paidOff F (B:=B) Z pin word o t i a b₀ θ costs)
    (west : sender F (B:=B) Z (W.westTape (word'.take a') a' T o') j costs)
    (match₀ : ∀ P₁ : Panel W word' T u, P₁.Actual o' → Crossing pin P₁ a' b' →
      EqAt U ((W.coord word' b':Int)-W.coord word b₀) i j ∧
        ∃ (P₀ : Panel W word T t) (val : Page U b), P₀.Actual o ∧ Crossing pin P₀ a b₀ ∧
          RoleMiddle L t u (W.coord word b₀) (W.coord word' b') i j P₀.ref P₁.ref ∧
          Stored F pin word o t i a b₀ costs val ∧ Stored F pin word' o' u j a' b' costs val) :
    paidOff F (B:=B) Z pin word' o' u j a' b' θ costs := by
  apply (post.split fin twin.symm).mpr
  refine ⟨west,(receiver_actual prev.high).mp clear.receiver,?_⟩
  have tests := ((prev.split fin twin).mp clear).2.2
  have reading := EastReading.of_twin fin prev.high.fit twin (F:=F)
  intro l' z' ask side
  have pos : ∃ P₁ : Panel W word' T u, P₁.Actual o' ∧ Crossing pin P₁ a' b' ∧
      (l'=P₁.ref ∨ z'=P₁.ref) := by
    rcases side with ⟨P₁,act,h,eq⟩|⟨P₁,act,h,eq⟩
    · exact ⟨P₁,act,h,.inl (ask.1.ends.1.same (post.high.first_role act h).known F.length_pos eq.symm)⟩
    exact ⟨P₁,act,h,.inr (ask.1.ends.2.1.same (post.high.first_role act h).known F.length_pos eq.symm)⟩
  obtain ⟨P₁,act,h,which⟩ := pos
  obtain ⟨aligned,P₀,val,actual,hit,rel,earlier,later⟩ := match₀ _ act h
  exact monitored prev.high post.high reading actual hit act h rel earlier later aligned
    post.axis tests ask which

end
end GSH.Vetting
