module

public import GSH.Dispatch.Real

@[expose] public section

/-!
The same conclusion in the late ordinary family. Offsets
are chosen after the guard and before any concrete witness.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}
variable {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {C : Clock D a₀}
  {J : Instructions D M V} {j : P.J} {family : Family K.n}
  {veto display : Int → Prop} {W : Assembly.Protection S.B veto display}
  {d b u l q κ o : Int} {g : High.Line A} {a₁ : P.B}
  {point₀ : PowerTrials.Point S.B z}
  {draft : S.B.Draft z (.ordinary family) j a₁ u}
  {plan : S.selected c j (shift f x) z family}

theorem late
    (tune : Pilot.Tune P a₀) (S₀ : Orbit.Stretch L f g q d l r)
    (space : 3*(L.k+q)≤δ) (wide : q≤Clock.trigger δ)
    (plan : S.selected c j (shift f x) z family)
    (draft : S.B.Draft z (.ordinary family) j a₁ u)
    (point₀ : PowerTrials.Point S.B z)
    (W : Assembly.Protection S.B veto display)
    (names : S.name j=J.call)
    (collar : ∀ α, Digit P.D α →
      Pilot.Collar S.B L family x (α+P.D*draft.value) q l r d)
    (room : (L.k+3*L.b+1).toNat+reserve n L.k<P.copies) :
    Nonempty (C.Spares J.requests f δ d L.m (S.initial c J.call f x z family veto display)) := by
  apply C.repetitive S₀ space
  intro s H h
  obtain ⟨α,e,tok⟩ := C.token tune S₀ wide (J.requests s) (x+P.D*draft.value)
  have many := C.all_late tune tok S₀.least.1 (Int.lt_of_lt_of_le S₀.least.1 S₀.size) (collar α e)
    (PowerTrials.Plan.uses plan draft point₀ W (α+P.D*draft.value)) e room
  obtain ⟨w,⟨i,tag,y,g,clean,offset,b₁,b₂,pass⟩,fresh⟩ := many H h
  exact ⟨w,⟨⟨_,_,S.real c g offset clean names⟩,b₁,b₂,pass⟩,fresh⟩

end Station
end
end GSH.Dispatch
