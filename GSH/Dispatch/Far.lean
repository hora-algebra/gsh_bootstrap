module

public import GSH.Dispatch.Trials

@[expose] public section

/-!
Separate the two displacements of a remote arm. A phase
certificate belongs to the tag and is verified only at
the actual cut. The usable service predicate is retained
for every remote continuation.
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

structure Far (j : P.J) (veto display : Int → Prop) (f : High.Line A)
    (x z m : Int) (role : Physical.Role K.n) (t : S.tag) (u w y : Int) : Prop where
  name : S.read t=S.name j
  kind : (S.F.info t).1=role
  clear : ∀ j, veto j → ¬S.B.marked j t.1
  sum : u+y=z
  forced : z=P.D-1 → S.F.tail t=true
  checks : S.exactTests t display z y
  west : West (S.X.atKey j) S.B t u w m (cut (shift f x) 0 w)
  east : ∀ h, Mix.Period.Same 0 (30*S.F.N) (shift (shift f x) w) h →
    East (S.X.atKey j) S.B t y m h

def readyFar (J : Instructions D M V) (veto display : Int → Prop) (f g : High.Line A)
    (x z m q : Int) (L : Orbit.Lamp A) (role : Physical.Role K.n)
    (Q : S.tag → Int → Int → Prop) (_s : Fin n) (b : Int) :=
  ∃ j t u y κ, S.name j=J.call ∧ S.Far j veto display f x z m role t u (b-x) y ∧
    (L.Q<q → L.allowed q g b κ) ∧ Q t u (b-x)

theorem farCheck (ok : S.Far j veto display f x z m role t u w y)
    (same : Mix.Period.Same 0 (30*S.F.N) (shift (shift f x) w) h)
    (le : w≤ρ) {test : Test p M V H}
    (yes : S.honest c (shift f x) z ρ test) :
    S.valid t test (S.resume (S.screen c z).rule t (block T (shift f x) w ρ)) := by
  have eq : S.resume (S.screen c z).rule t (block T (shift f x) w ρ)=
      S.result c (shift f x) z ρ :=
    West.replay _ ok.west (ok.east h same) ok.sum le
  rw [eq]
  exact S.valid_of_honest c (Int.le_trans ok.west.2.2.2.1 le) yes (.inl rfl)

theorem far_offered
    (sel : Orbit.Slot (C.demand (J.requests s) (Clock.limit L q δ)) f g q d l r K.τ v κ)
    (names : S.name j=J.call)
    (req : (Batch.order batch extraDraft mode point₀ W).Issued idx t u y)
    (clear : ∀ j, veto j → ¬S.B.marked j t.1)
    (phase : S.B.Aphase t.1=α)
    (legal : Pilot.Class S.B a₀ q x v w)
    (safe : Margins S.B L q d x l r w)
    (right : x+w+L.k≤r) (left : l+L.k+q≤x+w) (chosen : Q t u w) :
    S.readyFar J veto display f g x z m q L role Q s (x+w) ∧ l+L.k+q≤x+w ∧ x+w+L.k≤r ∧
      (C.demand (J.requests s) (Clock.limit L q δ)).Passes d 0 f (x+w) := by
  obtain ⟨⟨pass,large⟩,west,east⟩ := Pilot.Launch.accept sel req phase legal safe
  have ok : S.Far j veto display f x z m role t u w y :=
    ⟨S.agrees req.1.1,congrArg Prod.fst req.1.1,clear,req.1.2.2.2.2,
      fun h => req.1.2.1.trans (point₀.exhaust h),fun ne _ l =>
      (Batch.uses batch extraDraft mode point₀ W).verify req
        (by rw [req.1.1] at ne;exact ne) l,west,east⟩
  exact ⟨⟨j,t,u,y,κ,names,by rwa [show x+w-x=w by omega],large,by rwa [show x+w-x=w by omega]⟩,
    left,right,pass⟩
end Station
end
end GSH.Dispatch
