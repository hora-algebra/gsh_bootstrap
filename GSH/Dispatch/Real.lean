module

public import GSH.Dispatch.Plan
public import GSH.Dispatch.Honesty

@[expose] public section

/-!
Unilateral tests and agreement verification by the actual
moving primary. The check to be satisfied on an agreement may
depend on the right word and the concrete matched tag.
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

structure Shape (f : High.Line A) (z : Int) (family : Family K.n) : Prop where
  previous : SmallBefore S.F.toFrame (High.track S.G.Z f z) family.h.val
  all : family.late=false → SmallBefore S.F.toFrame (High.track S.G.Z f z) K.n
  large : family.late=true → (S.F.lev (family.h.val+1)).B≤
    3*(High.track S.G.Z f z (family.h.val+1)).raw

def exactTests (t : S.tag) (display : Int → Prop) (z y : Int) :=
  (S.F.info t).1 ≠ .inner → ∀ u, S.F.L t u →
    Pinning.passes S.B.W.P.A display (z/P.D)=
    Pinning.passes S.B.W.P.A display ((u+y)/P.D)

def Real (c₀ : Call p M V) (f : High.Line A) (z : Int) (family : Family K.n)
    (veto display : Int → Prop) (t : S.tag) (x y : Int) :=
  S.read t=c₀ ∧ (S.F.info t).1=.ordinary family ∧
  (∀ j, veto j → ¬S.B.marked j t.1) ∧
  S.Shape f z family ∧ S.exactTests t display z y ∧
  S.G.left t x (cut f 0 x) ∧ x+y=z ∧
  (z=P.D-1 → S.F.tail t=true) ∧
    ∀ h, Mix.Period.Same 0 (30*S.F.N) (shift f x) h →
      S.G.right t h y ∧
      ∀ r, 10*S.F.N≤r → r≤24*S.F.N →
      ∀ res, S.G.answers (S.screen c z).rule t h y r res →
        Pulse.Compatible T (request (S.west t) (S.east t)) (S.result c f z (x+r)) res

theorem real {idx : Fin P.copies} {δ : Int}
    (issue : (PowerTrials.Plan.order plan draft point₀ W o).Issued idx t δ y)
    (off : S.F.offset t=o) (ok : ∀ j, veto j → ¬S.B.marked j t.1)
    {name : Call p M V} (names : S.name j=name) :
    S.Real c name (shift f x) z family veto display t δ y := by
  have cmd : S.read t=S.name j := S.agrees issue.1.1
  obtain ⟨l,k⟩ := PowerTrials.Plan.usable issue off
  refine ⟨cmd.trans names,congrArg Prod.fst issue.1.1,ok,
    ⟨plan.sm,plan.allSmall,plan.far⟩,fun _ _ west =>
      (PowerTrials.Plan.uses plan draft point₀ W o).verify issue (by simp) west,
    l,issue.1.2.2.2.2,fun h => issue.1.2.1.trans (point₀.exhaust h),?_⟩
  unfold west east
  rw [cmd]
  exact k

def initial (name : Call p M V) (f : High.Line A) (x z : Int)
    (family : Family K.n) (veto display : Int → Prop) (_s : Fin n) (u : Int) :=
  ∃ t y, S.Real c name (shift f x) z family veto display t (u-x) y

theorem active
    (tune : Pilot.Tune P a₀) (pd : 0<d)
    {E₀ : Int → Prop} (small : Clock.Narrow L f d δ E₀)
    (plan : S.selected c j (shift f x) z family)
    (draft : S.B.Draft z (.ordinary family) j a₁ u)
    (point₀ : PowerTrials.Point S.B z)
    (W : Assembly.Protection S.B veto display)
    (names : S.name j=J.call) (onTime : family.late=false)
    (covers : ∀ tag y, S.F.L tag y → E₀ (x+y))
    (room : reserve n L.k < P.copies) :
    Nonempty (C.Spares J.requests f δ d L.m (S.initial c J.call f x z family veto display)) := by
  apply C.ordinary small
  intro t ref s H h
  have eq : Physical.Role.ordinary family=(.ordinary ⟨family.h,false⟩ : Physical.Role K.n) := by
    cases family
    simp_all
  have many := C.all_active tune pd small ref (J.requests s)
    (PowerTrials.Plan.uses plan draft point₀ W 0) eq
    (fun _ tag y _ e => covers tag y e.1.2.2.1) room
  obtain ⟨w,⟨i,tag,y,g,clean,fixed,cal,pass⟩,fresh⟩ := many H h
  exact ⟨w,⟨⟨_,_,S.real c g (PowerTrials.Plan.early onTime g) clean names⟩,fixed,cal,pass⟩,fresh⟩
end Station
end
end GSH.Dispatch
