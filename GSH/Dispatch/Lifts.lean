module

public import GSH.Dispatch.Runway

@[expose] public section

/-!
Allow one independent, additional finite index per tag.
The prescriptions for the count residues can be made in
advance for every index and every nominal displacement.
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

def timetable (S : Station K P) (W₀ : Int) (a : S.tag → Int → I → Int) :=
  ∀ t u j, Digit W₀ (a t u j)

def requested (S : Station K P) (R : Registry I num S.F.N) (L : Orbit.Lamp A)
    (W₀ step q d x l r left α : Int) (a : S.tag → Int → I → Int)
    (Q : S.tag → Int → Int → Prop)
    (t : S.tag) (u : Int) :=
  ∃ j k, k%W₀=a t u j ∧ max x l + margin L d num ≤ left+q*k+α ∧
    left+q*k+α + margin L d num ≤ r ∧
      (∀ e, 0<e → x+u+e*step=left+q*k+α → Mix.Guards.Lift R.book R.m e j u → Q t u (u+e*step))

def matrix (S : Station K P) (R : Registry I num S.F.N)
    (a : Orbit.Factors L) (step W₀ x q v left α : Int)
    (schedule : S.tag → Int → I → Int) :=
  ∀ t u j, Digit S.F.N u → Transfer R j a step W₀ x q v u left α (schedule t u j)

theorem arrange (common : Common a₀ d K.τ num)
    (base : Pilot.Basis R step W₀) (pos : 0<q) (short : q≤d)
    (phase : v%q=(left+α)%q) (x : Int) :
    ∃ a : S.tag → Int → I → Int, S.timetable W₀ a ∧ S.matrix R a₀ step W₀ x q v left α a := by
  have each (u : Int) (j : I) : ∃ h, Digit W₀ h ∧
      (Digit S.F.N u → Transfer R j a₀ step W₀ x q v u left α h) := by
    by_cases ok : Digit S.F.N u
    · obtain ⟨h,H⟩ := Pilot.positive common base pos short phase x j ok
      exact ⟨h,H.residue,fun _ => H⟩
    exact ⟨0,⟨Int.le_refl _,base.wp⟩,fun a => (ok a).elim⟩
  exact ⟨fun _ u j => Classical.choose (each u j),fun _ u j => (Classical.choose_spec (each u j)).1,
    fun _ u j => (Classical.choose_spec (each u j)).2⟩

theorem fits (span : S.Runway L d num x l r)
    (common : Common a₀ d K.τ num) (pos : 0<q) (short : q≤d)
    {a : S.tag → Int → I → Int}
    (sheet : S.matrix R a₀ step W₀ x q v left α a) (nom : Digit S.F.N u)
    (ok : S.requested R L W₀ step q d x l r left α a Q t u) :
    allowed S.B L a₀ q d x l r step v Q t u := by
  obtain ⟨j,k,h,early,late,pay⟩ := ok
  obtain ⟨long,travel⟩ := span.hop common pos short early late
  obtain ⟨e,p₁,e₁,p₂,safe⟩ := (sheet t u j nom).all k h (by have := nom.2;omega)
  rw [show left+q*k+α-x=u+e*step by omega] at travel
  exact ⟨e,p₂,travel,pay _ p₁ e₁ safe⟩

end Station
end
end GSH.Dispatch
