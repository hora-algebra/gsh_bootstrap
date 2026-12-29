module

public import GSH.Mixed.Geom.Angular

@[expose] public section

/-!
An explicit finite enumeration of the sites and of the visible
list. Its one-based positions are the numerical ranks used by
the verified orbit and naming algorithms.
-/
set_option autoImplicit false
namespace GSH.Recall.Line
open scoped Classical
noncomputable section
variable {P Q : Line} {x y p t a n δ g : Nat}
variable (P)

def sites : List Nat := (List.range P.bound).filter P.site

theorem sites_sorted : P.sites.Pairwise (· < ·) := List.pairwise_lt_range.filter _

theorem in_sites (x : Nat) : x ∈ P.sites ↔ x<P.bound ∧ P.site x := by
  simp only [sites,List.mem_filter,List.mem_range]

def menuTo (δ a n : Nat) : List Nat :=
  (List.range n).filter (fun x => decide (P.Visible δ a x))

def menu (δ a : Nat) : List Nat := P.menuTo δ a P.bound

theorem menu_sorted (δ a : Nat) : (P.menu δ a).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem in_menu (δ a x : Nat) : x ∈ P.menu δ a ↔ P.Visible δ a x := by
  simp only [menu,menuTo,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact ⟨And.right,fun h => ⟨h.live,h⟩⟩

theorem menu_step (δ a n : Nat) : P.menuTo δ a (n+1) =
    P.menuTo δ a n ++ (if P.Visible δ a n then [n] else []) := by
  simp [menuTo,List.range_succ,List.filter_append,List.filter_cons]

variable {P}

theorem Visible.test (h : P.Measured δ g) (initial : P.site a) (v : P.Visible δ a x)
    (before : n ≤ x) : P.Visible δ a n ↔ P.site n ∧ P.clock δ a ≤ P.clock δ n := by
  constructor
  · exact fun u => ⟨u.valid,P.ordered δ u.after⟩
  · rintro ⟨f,time⟩
    have after : a≤n := by
      by_cases l : n<a
      · have := h.gap l (Nat.lt_of_le_of_lt v.after v.live) f initial
        have := h.positive
        omega
      omega
    exact ⟨Nat.lt_of_le_of_lt before v.live,f,after,
      Nat.le_trans (P.ordered δ before) v.close⟩

theorem Visible.count (h : P.Measured δ g) (initial : P.site a) (v : P.Visible δ a x)
    (before : n ≤ x) :
    (P.menuTo δ a n).length=P.rank δ (P.clock δ a) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [menu_step,List.length_append,ih (by omega),rank_succ,v.test h initial (by omega)]
    split <;> rfl

theorem menu_prefix (P : Line) (δ a : Nat) (lo : n≤P.bound) :
    ∃ r, P.menu δ a=P.menuTo δ a n++r := by
  unfold menu
  generalize e : P.bound=m at lo ⊢
  clear e
  induction lo with
  | refl => exact ⟨[],(List.append_nil _).symm⟩
  | step _ ih =>
    obtain ⟨r,e⟩ := ih
    rw [menu_step,e,List.append_assoc]
    exact ⟨_,rfl⟩

theorem Visible.item (h : P.Measured δ g) (initial : P.site a) (v : P.Visible δ a x) :
    (P.menu δ a)[P.slot δ a x-1]? = some x := by
  obtain ⟨r,e⟩ := P.menu_prefix δ a (show x+1≤P.bound from v.live)
  rw [e,menu_step,ite_eq_left v,List.append_assoc,slot,Nat.add_sub_cancel,
    ←v.count h initial (Nat.le_refl x),List.getElem?_append_right (Nat.le_refl _),
    Nat.sub_self]
  rfl

theorem Right.menu_eq (h : P.Right Q t) (δ : Nat) :
    P.menu δ (P.pick t)=Q.menu δ (Q.pick t) := by
  have other : Q.Right P t := by
    refine ⟨h.stop.symm,fun j lo hi => (h.read j lo (by rwa [h.stop])).symm,?_,
      fun j lo => (h.threshold j lo).symm,h.delay.symm⟩
    intro j lo hi diff
    rw [←h.after (Nat.le_refl t)] at lo ⊢
    exact h.hidden j lo (by rwa [h.stop]) (Ne.symm diff)
  unfold menu menuTo
  rw [h.stop]
  apply List.filter_congr
  intro i _
  exact decide_eq_decide.mpr ⟨h.visible,other.visible⟩

end
end GSH.Recall.Line
