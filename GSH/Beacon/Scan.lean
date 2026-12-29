module

public import GSH.Beacon.Signals

@[expose] public section

/-!
Necessity of the two detectors. A genuine opening or finish
list is supplied either on its own incidence or through the
address at the opposite end of a single. The physical and the
effective mathematical high anchors need not be equal.
-/
set_option autoImplicit false
namespace GSH.Beacon
open Mix Mix.Residues Mix.Addresses Mix.Carry
open scoped Classical
noncomputable section
open Mixed.PacketSpec
variable {A : Type} {p : Param}
open Mix.Microscopic
variable {T : Tables p} {n : Nat} {P k a b c δ : Int}

namespace Ports
variable (D : Ports T n)

structure Item where
  goal : Target p
  onLeft : Option D.W.Raw
  onRight : Option D.E.Raw

def atEast (c : Int) (visible : Int → Prop) (i : D.Item) (L : Prop) :=
  D.W.reject (i.goal.opening-c) (T.name c i.goal) L
    (D.W.laterSet i.onLeft i.goal.opening c visible)

def atWest (c δ : Int) (M : Int → Prop) (Q : D.E.Coarse k) (i : D.Item) (L : Prop) :=
  D.E.reject (c-i.goal.finish) (T.name c i.goal) L
    (D.E.earlierSet i.onRight M Q δ i.goal.finish c)

def openReady (a : Int) (visible : Int → Prop) (i : D.Item) :=
  let x := i.goal.opening
  match i.onLeft with
  | some w => w.sees (x-a)
  | none => ∃ r j, (r=a ∨ visible r) ∧ D.W.hitY (x-r) j ∧ j.1.sees (x-a)

def finishReady (b c δ : Int) (M : Int → Prop) (Q : D.E.Coarse k) (i : D.Item) :=
  let x := i.goal.finish
  match i.onRight with
  | some w => w.sees (b-x)
  | none => δ≤3*(c-x) ∧ ∃ t j, Next M x t ∧ D.E.hitY (t-x) j ∧
      (δ≤5*(t-x) → D.E.coarse Q (t-x) j) ∧ j.1.sees (b-x)

variable {s : Fin n} {W : Back p → Prop} {Z : Ahead p → Prop} {i : D.Item}
  {L : Prop} {M visible : Int → Prop} {Q : D.E.Coarse k}

theorem later {j : D.W.Mark} (test : D.West a c W s j)
    (offer : D.openReady a visible i) (own : L)
    (past : ∀ e, W e → T.past i.goal e) : D.atEast c visible i L := by
  have yes := ((T.actual c W (fun _ => False) i.goal).mpr
    ⟨past,fun _ h => False.elim h⟩).1
  have hit := test.exactX
  have eq : i.goal.opening-a-(i.goal.opening-c)=c-a := by omega
  rw [←eq] at hit
  unfold openReady at offer
  unfold atEast
  cases f : i.onLeft with
  | some w =>
    simp only [f] at offer
    exact D.W.catches hit own yes (v:=w) rfl offer
  | none =>
    simp only [f] at offer
    obtain ⟨r,g,e,y,pred⟩ := offer
    exact D.W.catches hit own yes (D.W.reveal_later e test.exactY y) pred

theorem earlier {j : D.E.Mark} (test : D.East b c Z M s j)
    (hk : 0≤k) (margin : 10*k<δ)
    (offer : D.finishReady b c δ M Q i) (own : L)
    (future : ∀ f, Z f → T.tests i.goal f) : D.atWest c δ M Q i L := by
  have yes := ((T.actual c (fun _ => False) Z i.goal).mpr
    ⟨fun _ h => False.elim h,future⟩).2
  have hit := test.exactX
  have eq : b-i.goal.finish-(c-i.goal.finish)=b-c := by omega
  rw [←eq] at hit
  unfold finishReady at offer
  unfold atWest
  cases f : i.onRight with
  | some w =>
    simp only [f] at offer
    exact D.E.catches hit own yes (v:=w) rfl offer
  | none =>
    simp only [f] at offer
    obtain ⟨gap,t,g,nx,y,co,pred⟩ := offer
    obtain ⟨u,nu,w⟩ := test.exactY
    exact D.E.catches hit own yes (v:=g.1)
      ⟨by omega,D.E.reveal_earlier hk nx nu margin gap w y co⟩ pred

end Ports

end
end GSH.Beacon
