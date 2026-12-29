module

public import GSH.Mix.Cyclic
public import GSH.Mix.Tally

@[expose] public section

/-!
A single loss calculation for three uses of separated address sums:
the informed low veto (§10.3), the earlier positive veto (§14.4), and
the exceptional single-address center in §15.5. Optional terms stand for
zero or one nonzero address. A common positive support suffices, without
division or signed normalization of the addresses.
-/

set_option autoImplicit false
namespace GSH.Mix.Addresses
open GSH.Mix.Carry

variable {A : Type}

/-- The address of the blank is zero. -/
def value (addr : A → Int) : Option A → Int
  | none => 0
  | some x => addr x

/-- A consequence of separation of all sums of at most three terms.
Only the membership of the first positive term on the left is needed. -/
structure Book (A : Type) where
  addr : A → Int
  order : Int
  gap : Int
  pos : 0 ≤ gap
  support : ∀ (x : A) (u v i k l : Option A),
    Close order (addr x+value addr u+value addr v)
                (value addr i+value addr k+value addr l) gap →
      some x=i ∨ some x=k ∨ some x=l

namespace Book
variable (b : Book A) {t u v r s : Int} {x y z : A} {i j k l : Option A}
abbrev atOpt := value b.addr

theorem injective (e : Close b.order (b.addr x) (b.atOpt i) 0) : some x = i := by
  have h := b.support x none none i none none
  simp only [value,Int.add_zero] at h
  exact (h (e.mono b.pos)).resolve_right (by simp)

theorem optUnique (e : Close b.order (b.atOpt i) (b.atOpt j) 0) : i=j := by
  cases i with
  | some x => exact b.injective e
  | none =>
    cases j with
    | none => rfl
    | some y => exact (b.injective e.symm).symm

theorem hit (eq : Close b.order (b.addr x+b.atOpt i-b.atOpt j)
                        (b.addr y+b.atOpt k-b.atOpt l) b.gap) :
    some x=some y ∨ some x=k ∨ some x=j := by
  apply b.support x i l (some y) k j
  obtain ⟨d,lo,hi⟩ := eq
  change Close b.order (b.addr x+b.atOpt i+b.atOpt l)
                       (b.addr y+b.atOpt k+b.atOpt j) b.gap
  exact ⟨d,by omega,by omega⟩

def loss (t r : Int) (x : A) : Prop :=
  ∃ i j, some x ≠ j ∧ Close b.order t (b.addr x+b.atOpt i-b.atOpt j) r

theorem two (t : Int) (space : r+r ≤ b.gap) : Small (b.loss t r) 2 := by
  by_cases yes : ∃ x, b.loss t r x
  · obtain ⟨x,i,j,_,hx⟩ := yes
    have one : Small (fun y => y=x) 1 := Small.unique (fun _ _ a d => a.trans d.symm)
    have other : Small (fun y => some y=i) 1 := Small.unique (fun _ _ a d =>
      Option.some.inj (a.trans d.symm))
    apply (one.or other).implies
    rintro y ⟨k,l,neq,hy⟩
    have h := b.hit ((hy.symm.trans hx).mono space)
    rcases h with eq | eq | eq
    · exact Or.inl (Option.some.inj eq)
    · exact Or.inr eq
    · exact False.elim (neq eq)
  · exact Small.empty fun x hx => yes ⟨x,hx⟩

/-- A veto at a fixed true address total t, with the proposed right
summand β determined by that total and the current tag x. -/
def lowVeto (r : Int) (x : A) (β : Int) : Prop :=
  ∃ y i, y ≠ x ∧ Close b.order (b.addr y + β) (b.atOpt i) r

theorem low_cost (t : Int) (space : r+r ≤ b.gap) :
    Small (fun x => ∃ β, t=b.addr x+β ∧ b.lowVeto r x β) 2 := by
  apply (b.two t space).implies
  rintro x ⟨β,eq,y,i,neq,k,lo,hi⟩
  refine ⟨i,some y,?_,?_⟩
  · exact fun bad => neq (Option.some.inj bad).symm
  · change Close b.order t (b.addr x + b.atOpt i - b.addr y) r
    exact ⟨k,by omega,by omega⟩

def decode (t : Int) (x : A) (i : Option A) : Prop :=
  some x ≠ i ∧ Close b.order t (b.addr x-b.atOpt i) 0

theorem decode_unique (d : b.decode t x i) (e : b.decode t y j) :
    x=y ∧ i=j := by
  have same := d.2.symm.trans e.2
  have h := b.hit (x := x) (i := none) (j := i) (y := y) (k := none) (l := j)
    (by simp only [atOpt,value,Int.add_zero]; exact same.mono b.pos)
  have eq : x=y := by
    exact Option.some.inj ((h.resolve_right (by simp [d.1])))
  subst y
  refine ⟨rfl,b.optUnique ?_⟩
  obtain ⟨k,lo,hi⟩ := same
  refine ⟨-k,?_⟩
  rw [Int.neg_mul]
  omega

theorem nonzero (d : b.decode t x i) : ¬Close b.order t 0 0 := by
  intro zero
  have h := d.2.symm.trans zero
  apply d.1
  apply b.injective
  obtain ⟨k,lo,hi⟩ := h
  exact ⟨k,by omega,by omega⟩


/-- An earlier positive right on the large-period branch vetoes
zero, every single address, and an ordered difference naming a different
left index. The argument also covers a relative count of a full turn. -/
def largeVeto (t : Int) (h : A) : Prop :=
  Close b.order t 0 0 ∨ ∃ x i, b.decode t x i ∧ some h ≠ i

theorem large_safe {h : A} (ok : ¬b.largeVeto t h)
    (actual : Close b.order t (b.addr x-b.atOpt i) 0) : some h=i := by
  by_cases cancels : some x = i
  · apply False.elim
    apply ok
    left
    rw [←cancels] at actual
    simpa [atOpt,value] using actual
  · by_cases same : some h=i
    · exact same
    · exact False.elim (ok (Or.inr ⟨x,i,⟨cancels,actual⟩,same⟩))

theorem large_loss {h : A} (offset : Close b.order t (u-b.addr h) 0)
    (bad : b.largeVeto t h) : b.loss u 0 h := by
  rcases bad with zero | ⟨x,i,dec,neq⟩
  · obtain ⟨k,l,r⟩ := offset.symm.trans zero
    refine ⟨none,none,by simp,?_⟩
    simp only [atOpt,value,Int.add_zero,Int.sub_zero]
    exact ⟨k,by omega,by omega⟩
  · obtain ⟨k,l,r⟩ := offset.symm.trans dec.2
    refine ⟨some x,i,neq,?_⟩
    change Close b.order u (b.addr h+b.addr x-b.atOpt i) 0
    exact ⟨k,by omega,by omega⟩

theorem large_cost {centers : Int → Prop} (few : Small centers 2) :
    Small (fun h => ∃ u t, centers u ∧ Close b.order t (u-b.addr h) 0 ∧
           b.largeVeto t h) 4 := by
  have small := few.bind (r := fun u => b.loss u 0)
    (fun u _ => b.two u b.pos)
  apply small.implies
  rintro h ⟨u,t,yes,off,bad⟩
  exact ⟨u,yes,b.large_loss off bad⟩

/-- A small-phase test may also veto a difference whose second
address equals the actual receiving index. The extra condition is left
as a predicate because its truth is needed in the fallback argument. -/
def smallVeto (check : A → A → Prop) (t : Int) : Prop :=
  Close b.order t 0 0 ∨ (∃ x, b.decode t x none) ∨
  ∃ x f, b.decode t x (some f) ∧ check x f

theorem exceptional {h : A} {check : A → A → Prop}
    (offset : Close b.order t (u-b.addr h) 0)
    (extra : b.smallVeto check t) (notLost : ¬b.loss u 0 h) :
    ∃ x, Close b.order u (b.addr x) 0 ∧ check x h := by
  have no : ¬b.largeVeto t h := fun h' => notLost (b.large_loss offset h')
  rcases extra with zero | ⟨x,dec⟩ | ⟨x,f,dec,pass⟩
  · exact False.elim (no (Or.inl zero))
  · exact False.elim (no (Or.inr ⟨x,none,dec,by simp⟩))
  · have eq := Option.some.inj (b.large_safe no dec.2)
    subst f
    refine ⟨x,?_,pass⟩
    obtain ⟨k,lo,hi⟩ := offset.symm.trans dec.2
    simp only [atOpt,value] at lo hi
    exact ⟨k,by omega,by omega⟩

/-- The exceptional index is the same across all losses and all
digits. This stronger version of the last part of §15.5 needs only two
ordinary losses per center. -/
theorem backup {Eligible : A → Prop} {test : A → A → A → Prop}
    (cover : ∀ h, Eligible h → ∃ t, Close b.order t (u-b.addr h) 0 ∧
        b.smallVeto (test h) t)
    (room : ¬Small Eligible 2) :
    ∃ x, Close b.order u (b.addr x) 0 ∧
      ∀ h, Eligible h → ¬b.loss u 0 h → test h x h := by
  have nontrivial : ∃ h, Eligible h ∧ ¬b.loss u 0 h := by
    by_cases yes : ∃ h, Eligible h ∧ ¬b.loss u 0 h
    · exact yes
    · exact False.elim (room ((b.two u b.pos).implies
        (fun h good => Classical.byContradiction fun no => yes ⟨h,good,no⟩)))
  obtain ⟨h,good,no⟩ := nontrivial
  obtain ⟨t,e,bad⟩ := cover h good
  obtain ⟨x,exactAddress,_⟩ := b.exceptional e bad no
  refine ⟨x,exactAddress,?_⟩
  intro y yes safe
  obtain ⟨r,f,veto⟩ := cover y yes
  obtain ⟨z,exact',check⟩ := b.exceptional f veto safe
  have eq : x=z := Option.some.inj (b.injective (i := some z)
     (exactAddress.symm.trans exact'))
  exact eq.symm ▸ check

end Book
end GSH.Mix.Addresses

