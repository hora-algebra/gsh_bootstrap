module

public import GSH.Dispatch.Width

@[expose] public section

/-!
Small unshifted extras. One extra field can be filled after
the desired phase is known. The tests still to impose on the
extra must discard at most the stated number of copies.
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

def survives (S : Station K P) (j : P.J)
    (param : P.B) (v x z : Int) (role : Physical.Role K.n)
    (Q : S.tag → Int → Int → Prop) (cost : Nat) :=
  ∀ draft : S.B.Draft z role j param ((v-x)/P.D), ∀ req : Assembly.Request draft,
    ∃ bad : Fin P.copies → Prop, Mix.Small bad cost ∧
      ∀ i, ¬bad i → ∀ t u y, req.Issued i t u y → S.B.Aphase t.1=(v-x)%P.D →
        draft.Region ((v-x)%P.D) u → Q t u u

theorem undisturbed (j : P.J) (param : P.B) (v x z : Int) (role : Physical.Role K.n) :
    S.survives j param v x z role (fun _ _ _ => True) 0 := by
  intro draft req
  exact ⟨fun _ => False,⟨[],Nat.le_refl _,fun _ h => h.elim⟩,by intros; trivial⟩

theorem unshifted
    (tune : Tune P a₀) (S₀ : Orbit.Stretch L f g q d l r)
    (space : 3*(L.k+q)≤δ) (wide : d≤Clock.trigger δ)
    (mode : Mode S.B role m) (small : q≤L.Q)
    (valid : S.cert f x z q l r m) (ok : S.Outer L q d x l r)
    (point₀ : PowerTrials.Point S.B z)
    (W : Assembly.Protection S.B veto display)
    (room : cost+reserve n L.k<P.copies)
    (go : ∀ s v κ, Orbit.Slot (C.demand (J.requests s) (Clock.limit L q δ)) f g q d l r K.τ v κ →
       ∃ j param, S.name j=J.call ∧ S.survives j param v x z role Q cost) :
    Nonempty (C.Spares J.requests f δ d 0 (S.readyFar J veto display f g x z m q L role Q)) := by
  apply S.transfer S₀ space wide mode (fun _ => tune.cutoff.symm ▸ small) valid
    ok.reps point₀ W (Int.le_refl _) room
  intro s v κ sel
  obtain ⟨j,param,named,loss⟩ := go s v κ sel
  refine ⟨j,param,(v-x)/P.D,(v-x)%P.D,named,Ordinary.rem P.pos _,?_⟩
  intro draft req
  obtain ⟨bad,sm,h⟩ := loss draft req
  refine ⟨bad,sm,?_⟩
  intro i e t u y g tag hit
  have fit := ok.fits hit.large hit.short
  have seen := Pilot.unshifted tune small S₀.least.1 hit
  exact ⟨0,by simpa only [Int.zero_mul,Int.add_zero] using And.intro seen (And.intro fit (h i e _ _ _ g tag hit))⟩

theorem all_small_extra
    (tune : Tune P a₀) (S₀ : Orbit.Stretch L f g q d l r)
    (space : 3*(L.k+q)≤δ) (wide : d≤Clock.trigger δ)
    (mode : Mode S.B role m) (small : q≤L.Q)
    (valid : S.cert f x z q l r m) (ok : S.Outer L q d x l r)
    (point₀ : PowerTrials.Point S.B z)
    (W : Assembly.Protection S.B veto display)
    (room : reserve n L.k<P.copies) (j : P.J) (param : P.B) (names : S.name j=J.call) :
    Nonempty (C.Spares J.requests f δ d 0
      (S.readyFar J veto display f g x z m q L role (fun _ _ _ => True))) :=
  S.unshifted tune S₀ space wide mode small valid ok point₀ W (cost:=0) (by simpa)
    (fun _ v _ _ => ⟨j,param,names,S.undisturbed _ _ _ _ _ _⟩)

end Station
end
end GSH.Dispatch
