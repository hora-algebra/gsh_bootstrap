module

public import GSH.Dispatch.Lifts

@[expose] public section

/-!
Choice in the positive family. The low calculation can make
independent requests on all additional finite indices, using
the full angular phase and the actual tag on every copy.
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
open Mix.Residues
variable {I : Type} {num step W₀ left : Int} {R : Registry I num S.F.N}
    {cost : Nat} {nom era : Int}

def allocation (S : Station K P) (R : Registry I num S.F.N)
    (L : Orbit.Lamp A) (W₀ step q d x z l r left : Int)
    (g : High.Line A) (name : Call p M V) (Q : S.tag → Int → Int → Prop)
    (cost : Nat) :=
  ∀ α, Digit q α → (L.Q<q → L.allowed q g (left+α) α) →
   ∀ a : S.tag → Int → I → Int, S.timetable W₀ a →
    ∃ j param o b, S.name j=name ∧ Digit P.D b ∧
    ∀ draft : S.B.Draft z .positive j param o, ∀ req : Assembly.Request draft,
      ∃ bad : Fin P.copies → Prop, Mix.Small bad cost ∧
        ∀ i, ¬bad i → ∀ t u y, req.Issued i t u y → S.B.Aphase t.1=b →
          draft.Region b u → S.requested R L W₀ step q d x l r left α a Q t u

theorem shiftPositions
    (common : Common a₀ d K.τ num) (base : Pilot.Basis R step W₀)
    (span : S.Runway L d num x l r)
    (S₀ : Orbit.Stretch L f g q d l r)
    (aligned : L.Q<q → L.enters q g left)
    (sel : Orbit.Slot (C.demand (J.requests s) (Clock.limit L q δ)) f g q d l r K.τ v κ)
    (go : S.allocation R L W₀ step q d x z l r left g J.call Q cost) :
    S.roomAt L a₀ q d x l r z v step J.call .positive Q cost := by
  have p₀ := S₀.least.1
  obtain ⟨α,fine,phase,cond⟩ := span.phase common p₀ S₀.size sel S₀.least aligned
  have yes (h : L.Q<q) : L.allowed q g (left+α) α := by
    obtain ⟨y,u,w,y₀,y₁,_⟩ := span.room common p₀ S₀.size v
    have eq := (down u (Int.dvd_mul_right ..)).trans phase
    have ok := (sel.use y u w y₀ y₁).2 h
    rw [←cond h] at ok
    exact L.allowed_congr eq ok
  obtain ⟨a,fits,sheet⟩ := S.arrange common base p₀ S₀.size phase x
  obtain ⟨j,param,o,b,name,tag,chosen⟩ := go α fine yes a fits
  refine ⟨j,param,o,b,name,tag,?_⟩
  intro draft req
  obtain ⟨bad,j₀,j₁⟩ := chosen draft req
  refine ⟨bad,j₀,?_⟩
  intro i ok t u y e f hit
  have nom : Digit S.F.N u := by
    have hl : 10000*S.width<u := hit.large
    have hs : 1000*u<S.F.N := hit.short
    have := S.width_bounds
    exact ⟨by omega,by omega⟩
  exact S.fits span common p₀ S₀.size sheet nom (j₁ _ ok _ _ _ e f hit)

theorem shifted
    (common : Common a₀ d K.τ num) (base : Pilot.Basis R step W₀)
    (span : S.Runway L d num x l r)
    (S₀ : Orbit.Stretch L f g q d l r)
    (space : 3*(L.k+q)≤δ) (wide : d≤Clock.trigger δ)
    (aligned : L.Q<q → L.enters q g left)
    (pt : PowerTrials.Point S.B z)
    (W : Assembly.Protection S.B veto display) (long : S.F.N≤step)
    (room : cost+reserve n L.k<P.copies)
    (go : S.allocation R L W₀ step q d x z l r left g J.call Q cost) :
    Nonempty (C.Spares J.requests f δ d 0
      (S.readyFar J veto display f g x z (S.F.lev K.n).L q L .positive Q)) := by
  have mode : Mode S.B .positive (S.F.lev K.n).L := .inr ⟨.inr rfl,rfl⟩
  exact S.transfer S₀ space wide mode (by intro e;cases e) (.inr rfl)
    (span.reps common S₀.least.1 S₀.size) pt W long room
    (fun _ _ _ sel => S.shiftPositions common base span S₀ aligned sel go)

end Station
end
end GSH.Dispatch
