module

public import GSH.Dispatch.Interior

@[expose] public section

/-!
The joint spare construction on either unshifted interval.
For the inner one only the onset at the first long answer
has to be provided in addition to the margins. Each
parameter can depend on the spare and the demanded phase.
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
open Pilot
variable {role : Physical.Role K.n} {Q : S.tag → Int → Int → Prop}
    {mode : Mode S.B role m} {α v w y' iso : Int}
    {extraDraft : S.B.Draft z role j a₁ o}
    {batch : Pilot.Launch (S.X.atKey j) extraDraft a₀ f m q d x l r v α}
    {s : Fin n} {idx : Fin P.copies}

variable {cost : Nat}

def access (S : Station K P) (C : Clock D a₀) (J : Instructions D M V)
    (f g : High.Line A) (q d l r δ x z : Int) (role : Physical.Role K.n)
    (Q : S.tag → Int → Int → Prop) (cost : Nat) :=
  ∀ s v κ, Orbit.Slot (C.demand (J.requests s) (Clock.limit L q δ)) f g q d l r K.τ v κ →
     ∃ j param, S.name j=J.call ∧ S.survives j param v x z role Q cost

theorem small_backup
    (tune : Tune P a₀) (space : S.Room L f x d δ) (shape : S.Shape (shift f x) z family)
    (early : L.Q≤P.pad) (small : q≤L.Q)
    (per : Mix.Period.Least q g) (same : Mix.Period.Same l r f g)
    (onset : l≤x+500*S.width) (late : S.farEnd L d x r)
    (starts : family.late=true → l≤x+(S.F.lev (family.h.val+1)).W)
    (pt : PowerTrials.Point S.B z) (W : Assembly.Protection S.B veto display)
    (room : cost+reserve n L.k<P.copies)
    (go : S.access C J f g q d l r δ x z .inner Q cost) :
    Nonempty (C.Spares J.requests f δ d 0
      (S.readyFar J veto display f g x z (q*K.τ) q L .inner Q)) := by
  obtain ⟨S₀,ok,ends,h,t⟩ := S.smallStretch space early small per same onset late
  have cert := S.inner shape (S.small_room early small per.1).1 per.1 starts ends
  have mode : Mode S.B .inner (q*K.τ) :=
    .inl ⟨rfl,q,per.1,tune.cutoff.symm ▸ small,rfl⟩
  exact S.unshifted tune S₀ h t mode small cert ok pt W room go

theorem small_outer
    (tune : Tune P a₀) (space : S.Room L f x d δ)
    (early : L.Q≤P.pad) (small : q≤L.Q)
    (per : Mix.Period.Least q g) (same : Mix.Period.Same l r f g)
    (onset : l≤x+500*S.width) (late : S.farEnd L d x r)
    (pt : PowerTrials.Point S.B z) (W : Assembly.Protection S.B veto display)
    (room : cost+reserve n L.k<P.copies)
    (go : S.access C J f g q d l r δ x z .outer Q cost) :
    Nonempty (C.Spares J.requests f δ d 0
      (S.readyFar J veto display f g x z (S.F.lev K.n).L q L .outer Q)) := by
  obtain ⟨S₀,ok,_,h,t⟩ := S.smallStretch space early small per same onset late
  have mode : Mode S.B .outer (S.F.lev K.n).L := .inr ⟨.inl rfl,rfl⟩
  exact S.unshifted tune S₀ h t mode small (.inr rfl) ok pt W room go

end Station
end
end GSH.Dispatch
