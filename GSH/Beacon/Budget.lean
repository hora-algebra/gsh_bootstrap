module

public import GSH.Beacon.Scan

@[expose] public section

/-!
Uniform spare budget on a family. Sites and observations may
vary from one arm to another. The only list bounds are on the
unions of actual targets and of actual visible positions.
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

def each (p : Param) := 5+(1+p.B)*p.B
def required (p : Param) := p.B*each p+p.B*each p+1

structure Family (k : Int) where
  first : Int
  anchor : Int
  spacing : Int
  marker : Int → Prop
  wide : D.E.Coarse k
  spot : Fin n → Int
  visible : Fin n → Int → Prop
  back : Fin n → Back p → Prop
  ahead : Fin n → Ahead p → Prop
  onW : Fin n → D.Item → Prop
  onE : Fin n → D.Item → Prop
  near : Fin n → Prop

namespace Family
variable {D} (F : D.Family k)

def later (i : D.Item) := ∃ s, F.onE s i
def earlier (i : D.Item) := ∃ s, F.onW s i

structure Covered : Prop where
  hp : 0≤k
  distinct : Channel.Separate k F.spot
  east : ∀ s, ∃ j, D.East F.anchor (F.spot s) (F.ahead s) F.marker s j ∧ j.2=s
  west : ∀ s, ∃ j, D.West F.first (F.spot s) (F.back s) s j ∧ j.2=s
  sites : Mix.Small (fun r => ∃ s, F.visible s r) p.B
  more : Mix.Small F.later p.B
  less : Mix.Small F.earlier p.B
  coarse : ∀ i, F.earlier i → i.onRight=none →
    D.E.Clears F.marker F.wide F.spacing i.goal.finish F.spot

def east (s : Fin n) (i : D.Item) :=
  D.atEast (F.spot s) (F.visible s) i (F.onE s i)

def west (s : Fin n) (i : D.Item) :=
  D.atWest (F.spot s) F.spacing F.marker F.wide i (F.onW s i)

def realE (s : Fin n) (i : D.Item) :=
  F.onE s i ∧ ∀ e, F.back s e → T.past i.goal e

def realW (s : Fin n) (i : D.Item) :=
  F.onW s i ∧ ∀ e, F.ahead s e → T.tests i.goal e

def free (s : Fin n) :=
  ¬ F.near s ∧ (∀ i, ¬F.west s i) ∧ (∀ i, ¬F.east s i)

def real (s : Fin n) :=
  F.near s ∨ (∃ i, F.realW s i) ∨ ∃ i, F.realE s i

variable (h : F.Covered)
include h

theorem east_cost (i : D.Item) :
    Mix.Small (fun s => F.east s i ∧ ¬F.realE s i) (each p) := by
  have b := D.W.later_cost (p:=F.first) (x:=i.goal.opening) i.onLeft h.sites (by
    intro s
    obtain ⟨j,e,g⟩ := h.west s
    exact ⟨j,e.exactY,g⟩)
  apply D.W.bound b (i.goal.opening-F.first)
  rintro s ⟨bad,no⟩
  obtain ⟨_,test,_⟩ := h.west s
  have act := test.exactX
  rw [← show i.goal.opening-F.first-(i.goal.opening-F.spot s)=F.spot s-F.first
    by omega] at act
  apply D.W.wrong act _ bad
  rintro ⟨own,yes⟩
  exact no ⟨own,yes _ rfl⟩

theorem west_cost (i : D.Item) (u : F.earlier i) :
    Mix.Small (fun s => F.west s i ∧ ¬F.realW s i) (each p) := by
  have b := D.E.earlier_cost i.onRight h.distinct h.hp (h.coarse _ u) (by
    intro s
    obtain ⟨j,e,g⟩ := h.east s
    obtain ⟨r,q,l⟩ := e.exactY
    exact ⟨r,q,j,l,g⟩)
  apply D.E.bound b (F.anchor-i.goal.finish)
  rintro s ⟨bad,no⟩
  obtain ⟨_,test,_⟩ := h.east s
  have act := test.exactX
  rw [← show F.anchor-i.goal.finish-(F.spot s-i.goal.finish)=F.anchor-F.spot s
    by omega] at act
  apply D.E.wrong act _ bad
  rintro ⟨own,yes⟩
  exact no ⟨own,yes _ rfl⟩

theorem budget :
    Mix.Small (fun s => ¬F.free s ∧ ¬F.real s) (p.B*each p+p.B*each p) := by
  have one := h.less.bind (r:=fun i s => F.west s i ∧ ¬F.realW s i)
    (fun i hi => F.west_cost h i hi)
  have two := h.more.bind (r:=fun i s => F.east s i ∧ ¬F.realE s i)
    (fun i _ => F.east_cost h i)
  apply (one.or two).implies
  rintro s ⟨bad,no⟩
  apply Classical.byContradiction
  intro g
  refine bad ⟨fun e => no (Or.inl e),?_,?_⟩
  · intro i e
    exact g (Or.inl ⟨i,⟨s,e.1⟩,e,fun v => no (Or.inr (Or.inl ⟨_,v⟩))⟩)
  · intro i e
    exact g (Or.inr ⟨i,⟨s,e.1⟩,e,fun v => no (Or.inr (Or.inr ⟨_,v⟩))⟩)

theorem select (enough : required p≤n) : ∃ s, F.free s ∨ F.real s := by
  obtain ⟨s,ok⟩ := finFree (F.budget h) (by unfold required at enough;omega)
  by_cases yes : F.free s
  · exact ⟨s,Or.inl yes⟩
  · exact ⟨s,Or.inr (Classical.byContradiction (fun a => ok ⟨yes,a⟩))⟩

theorem lost (enough : required p≤n) (none : ∀ s, ¬F.free s) : ∃ s, F.real s := by
  obtain ⟨s,e⟩ := F.select h enough
  exact ⟨_,e.resolve_left (none s)⟩

end Family
end Ports

end
end GSH.Beacon
