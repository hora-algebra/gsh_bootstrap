module

public import GSH.Dispatch.Flight

@[expose] public section

/-!
The numerical and unilateral proof for one whole remote
family. Outstanding restrictions are expressed as a bound on
lost concrete copies, and a condition on the accepted nominal
positions before moving them into the pure interval.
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

def rep (S : Station K P) (q x l r v : Int) :=
  ∃ w, (x+w)%(q*K.τ)=v%(q*K.τ) ∧ (S.F.lev K.n).M+K.τ*q≤w ∧
      Pulse.Warm q K.τ (l-x) (r-x) w

def cert (S : Station K P) (f : High.Line A) (x z q l r m : Int) :=
  ValidMode S.F.toFrame (High.track S.G.Z (shift f x) z) q (l-x) (r-x) m

def roomAt (S : Station K P) (L : Orbit.Lamp A) (a : Orbit.Factors L)
    (q d x l r z v step : Int) (name : Call p M V)
    (role : Physical.Role K.n) (Q : S.tag → Int → Int → Prop)
    (cost : Nat) :=
  ∃ j b₀ o α, S.name j=name ∧ Digit P.D α ∧
  ∀ draft : S.B.Draft z role j b₀ o, ∀ req : Assembly.Request draft,
    ∃ bad : Fin P.copies → Prop, Mix.Small bad cost ∧
      ∀ i, ¬bad i → ∀ t u y, req.Issued i t u y → S.B.Aphase t.1=α →
        draft.Region α u → allowed S.B L a q d x l r step v Q t u

variable {cost : Nat} {step : Int}

theorem transfer
    (S₀ : Orbit.Stretch L f g q d l r)
    (space : 3*(L.k+q)≤δ) (wide : d≤Clock.trigger δ)
    (mode : Mode S.B role m) (small : role=.inner → q≤P.Q₀)
    (valid : S.cert f x z q l r m) (rep₀ : ∀ v, S.rep q x l r v)
    (point₀ : PowerTrials.Point S.B z)
    (W : Assembly.Protection S.B veto display) (long : S.F.N≤step)
    (room : cost+reserve n L.k<P.copies)
    (go : ∀ s v κ, Orbit.Slot (C.demand (J.requests s) (Clock.limit L q δ)) f g q d l r K.τ v κ →
       S.roomAt L a₀ q d x l r z v step J.call role Q cost) :
    Nonempty (C.Spares J.requests f δ d 0 (S.readyFar J veto display f g x z m q L role Q)) := by
  apply C.repetitive S₀ space
  intro s
  obtain ⟨v,κ,sel⟩ := C.thin S₀ wide (J.requests s) K.τ
  obtain ⟨j,b₀,o,α,names,fine,all⟩ := go s v κ sel
  obtain ⟨draft⟩ := S.B.prepare z role j b₀ o
  obtain ⟨w,ph,large,warm⟩ := rep₀ v
  obtain ⟨batch⟩ := Pilot.supply (S.X.atKey j) S₀ draft a₀ small ph large warm mode valid α
  obtain ⟨bad,h,e⟩ := all draft (Batch.order batch draft mode point₀ W)
  exact S.flight sel names long batch mode point₀ W fine h room
    (fun i ok t u y g _ phase => e i ok t u y g phase)

end Station
end
end GSH.Dispatch
