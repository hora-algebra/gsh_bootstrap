module

public import GSH.Inscription.Names
public import GSH.Lookout.Retain

@[expose] public section

/-! Keeping an arbitrary prescribed early label in each ordinary
seat, including a late reservation using the power collar. -/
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


variable (C₀ : Necklaces.Equipment S D L.Q) (h₀ : Setup.Header D M V)

variable {X : Type} (μ : Inscription.Labels C₀ X) (ξ : X)

def labeled (name : Call p M V) (f : High.Line A) (x z : Int)
    (family : Family K.n) (veto display : Int → Prop) (_s : Fin n) (u : Int) :=
  ∃ t y, S.Real c name (shift f x) z family veto display t (u-x) y ∧ C₀.label t=h₀ ∧ μ.stamp t=ξ

theorem activeMarked
    (tune : Pilot.Tune P a₀) (pd : 0<d)
    {E₀ : Int → Prop} (small : Clock.Narrow L f d δ E₀)
    (plan : S.selected c j (shift f x) z family)
    (draft : S.B.Draft z (.ordinary family) j a₁ u)
    (point₀ : PowerTrials.Point S.B z)
    (W : Assembly.Protection S.B veto display)
    (names : S.name j=J.call) (early : C₀.read j=h₀) (label : μ.read j=ξ) (onTime : family.late=false)
    (covers : ∀ tag y, S.F.L tag y → E₀ (x+y))
    (room : reserve n L.k < P.copies) :
    Nonempty (C.Spares J.requests f δ d L.m (S.labeled c C₀ h₀ μ ξ J.call f x z family veto display)) := by
  apply C.ordinary small
  intro t ref s H h
  have eq : Physical.Role.ordinary family=(.ordinary ⟨family.h,false⟩ : Physical.Role K.n) := by
    cases family
    simp_all
  have many := C.all_active tune pd small ref (J.requests s)
    (PowerTrials.Plan.uses plan draft point₀ W 0) eq
    (fun _ tag y _ e => covers tag y e.1.2.2.1) room
  obtain ⟨w,⟨i,tag,y,g,clean,fixed,cal,pass⟩,fresh⟩ := many H h
  exact ⟨w,⟨⟨_,_,S.real c g (PowerTrials.Plan.early onTime g) clean names,(C₀.stored g).1.trans early,(μ.tag g).trans label⟩,fixed,cal,pass⟩,fresh⟩

theorem lateMarked
    (tune : Pilot.Tune P a₀) (S₀ : Orbit.Stretch L f g q d l r)
    (space : 3*(L.k+q)≤δ) (wide : q≤Clock.trigger δ)
    (plan : S.selected c j (shift f x) z family)
    (draft : S.B.Draft z (.ordinary family) j a₁ u)
    (point₀ : PowerTrials.Point S.B z)
    (W : Assembly.Protection S.B veto display)
    (names : S.name j=J.call) (early : C₀.read j=h₀) (label : μ.read j=ξ)
    (collar : ∀ α, Digit P.D α →
      Pilot.Collar S.B L family x (α+P.D*draft.value) q l r d)
    (room : (L.k+3*L.b+1).toNat+reserve n L.k<P.copies) :
    Nonempty (C.Spares J.requests f δ d L.m (S.labeled c C₀ h₀ μ ξ J.call f x z family veto display)) := by
  apply C.repetitive S₀ space
  intro s H h
  obtain ⟨α,e,tok⟩ := C.token tune S₀ wide (J.requests s) (x+P.D*draft.value)
  have many := C.all_late tune tok S₀.least.1 (Int.lt_of_lt_of_le S₀.least.1 S₀.size) (collar α e)
    (PowerTrials.Plan.uses plan draft point₀ W (α+P.D*draft.value)) e room
  obtain ⟨w,⟨i,tag,y,g,clean,offset,b₁,b₂,pass⟩,fresh⟩ := many H h
  exact ⟨w,⟨⟨_,_,S.real c g offset clean names,(C₀.stored g).1.trans early,(μ.tag g).trans label⟩,b₁,b₂,pass⟩,fresh⟩

theorem trialsMarked
    (clean : c.mark=none) (C : Clock D a₀) (tune : Pilot.Tune P a₀)
    (room : S.Room L f x d δ) (J : Instructions D M V)
    (key : h₀.call=J.call)
    (point : PowerTrials.Point S.B z)
    (vetoed : Mix.Small veto P.K) {n₀ : Nat}
    (view : Mix.Small display n₀) (fits : n₀*n₀≤P.fix)
    (enough : (L.k+3*L.b+1).toNat+reserve n L.k<P.copies)
    (guard : P.B) (phase : Int) :
    ∃ family : Family K.n, Nonempty
      (C.Spares J.requests f δ d L.m (S.labeled c C₀ h₀ μ ξ J.call f x z family veto display)) := by
  obtain ⟨j,early,label⟩ := μ.write h₀ ξ
  have e : S.name j=J.call := (C₀.command j).trans ((congrArg Setup.Header.call early).trans key)
  obtain ⟨family,⟨plan⟩⟩ := S.selection c clean j (shift f x) z
  obtain ⟨draft⟩ := S.B.prepare z (.ordinary family) j guard phase
  obtain ⟨w⟩ := S.B.protect vetoed view fits
  refine ⟨family,?_⟩
  cases use : family.late with
  | false =>
    refine S.activeMarked c C₀ h₀ μ ξ tune room.pd room.narrow plan draft point w e early label use ?_ (by omega)
    intro tag y ok
    obtain ⟨early,late,_⟩ := S.F.left ok
    exact ⟨by omega,by omega⟩
  | true =>
    obtain ⟨q,g,l,r,h,space,wide,collar⟩ := S.periodic c room plan use
    exact S.lateMarked c C₀ h₀ μ ξ tune h space wide plan draft point w e early label (fun _ _ => collar _) enough

end Station
end
end GSH.Dispatch
