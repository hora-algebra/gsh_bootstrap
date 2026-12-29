module

public import GSH.Mix.Families

@[expose] public section

/-!
The two filtering properties from §2.6. Witnesses use one ordered
pair and, if a subtraction is requested, a single name supplying all
left digits. Their digit entries need not be coupled beyond the fixed
names. This is enough for arbitrary subsequent unilateral restrictions.
-/

set_option autoImplicit false
namespace GSH.Mix.Filters
open GSH.Mix.Carry GSH.Mix.Holes

variable {A Λ F B C : Type} {M : Nat} {d R : Int}
namespace Names
variable (q : Names A Λ F B C M)

def subLeft (i : Slot F B C M d) (k : Option A) (x : Int) : Prop :=
  match k with
  | none => x=0
  | some v => Role.left d (q.role i v) x

def raw (i : Slot F B C M d) (w u : A) (k : Option A) (z R : Int) : Prop :=
  ∃ x y v, Role.left d (q.role i u) x ∧ Role.right d (q.role i w) y ∧
    q.subLeft i k v ∧ Close (order d) z (x+y-v) R

def witness (R : Int) (l : Λ) (Z : Slot F B C M d → Int)
    (w u : A) (k : Option A) : Prop :=
  q.near l (q.claim w) ∧ u≠w ∧
    ∀ i, q.designated i l (q.name w) → q.raw i w u k (Z i) R

def crowded (R : Int) (l : Λ) (Z : Slot F B C M d → Int) : Prop :=
  ∃ w u k, q.witness R l Z w u k

def separated (l m : Λ) : Prop := ∀ e, q.near l e → ¬q.near m e

variable {Z : Slot F B C M d → Int} {v w u : A} {l : Λ}

/-- A left zero with a right at an external vector too far from l
cannot be certified by any active unequal pair targeted at l. -/
theorem passive_left (p : Size d R)
    (far : ¬q.near l (q.claim v))
    (right : ∀ i, Role.right d (q.role i v) (Z i)) :
    ¬q.witness R l Z w u none := by
  classical
  rintro ⟨near,diff,all⟩
  have distinct : v≠w := fun h => far (h.symm ▸ near)
  let pool := [u,w,v]
  have short : pool.length≤42 := by simp [pool]
  have nd : [v,w].Nodup := by simp [distinct]
  have small : [v,w].length≤14 := by simp
  have inside : ∀ x, x ∈ [v,w] → x ∈ pool := by
    intro x hx
    simp [pool] at *
    rcases hx with rfl | rfl <;> simp
  have designate : ∀ x, x ∈ [v,w] → q.near l (q.claim x) → q.name x=q.name w := by
    intro x hx yes
    simp at hx
    rcases hx with rfl | rfl
    · exact False.elim (far yes)
    · rfl
  by_cases same : u=v
  · subst u
    obtain ⟨t,ok,sep⟩ := p.disjoint_role
    let g := fun x => if x=v then t else Role.zero
    have legal : ∀ x, x ∈ [v,w] → Role.legal d (g x) := by
      intro x _
      unfold g
      split
      · exact ok
      · trivial
    obtain ⟨i,set,_,assure⟩ := q.install short (sites:=[l]) (by simp)
      nd small inside g legal
    have approved := assure l (by simp) _ designate
    obtain ⟨x,y,b,hx,hy,hb,e⟩ := all i approved
    have f := right i
    rw [set v (by simp)] at hx f
    rw [set w (by simp)] at hy
    simp only [g,ite_eq_left,ite_eq_right distinct.symm,Role.right] at hx hy f
    have a : b=0 := hb
    rw [a,hy,Int.add_zero,Int.sub_zero] at e
    exact sep x (Z i) hx f e
  · let g := fun x => if x=v then Role.zero else Role.high
    have legal : ∀ x, x ∈ [v,w] → Role.legal d (g x) := by
      intro x _
      unfold g
      split <;> trivial
    obtain ⟨i,set,blank,assure⟩ := q.install short (sites:=[l]) (by simp)
      nd small inside g legal
    have approved := assure l (by simp) _ designate
    obtain ⟨x,y,b,hx,hy,hb,e⟩ := all i approved
    have f := right i
    rw [set v (by simp)] at f
    rw [set w (by simp)] at hy
    rw [blank u (by simp [pool]) (by simp [same,diff])] at hx
    simp only [g,ite_eq_left,ite_eq_right distinct.symm,Role.right,Role.left] at hx hy f
    have a : b=0 := hb
    rw [a,hy,hx,f,Int.zero_add,Int.sub_zero] at e
    exact p.high_ne_zero e

/-- A fixed center has fewer than seventy separated witnesses, even
allowing each its own source and optional subtractor. -/
theorem separated_bound (p : Size d R)
    (ext : A → Λ) (source : A → A) (sub : A → Option A)
    {l : List A} (nd : l.Nodup)
    (sep : ∀ x y, x ∈ l → y ∈ l → x≠y → q.separated (ext x) (ext y))
    (hit : ∀ w, w ∈ l → q.witness R (ext w) Z w (source w) (sub w)) :
    l.length ≤ 69 := by
  classical
  by_cases few : l.length≤69
  · exact few
  let edge := fun x y => source x=y ∨ sub x=some y
  have bounded : ∀ x, x ∈ l → Small (edge x) 2 := by
    intro x _
    have s : Small (fun y => source x=y) 1 :=
      Small.unique fun _ _ a b => a.symm.trans b
    have k : Small (fun y => sub x=some y) 1 :=
      Small.unique fun _ _ a b => Option.some.inj (a.symm.trans b)
    exact s.or k
  obtain ⟨z,free⟩ := Greedy.extract (n:=14) nd (by omega) bounded
  let pool := z ++ z.map source ++ z.filterMap sub
  have short : pool.length ≤ 42 := by
    unfold pool
    rw [List.length_append,List.length_append,List.length_map,free.size]
    have := List.length_filterMap_le sub z
    have := free.size
    omega
  let centers := z.map ext
  have narrow : centers.length≤14 := by simp [centers,free.size]
  have inPool : ∀ x, x ∈ z → x ∈ pool :=
    fun x hx => List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hx)))
  obtain ⟨spot,found⟩ := Greedy.positions free.nodup
  let g := fun x => Role.mask (chosen d R (sub x=some x) (spot x))
  have safe : ∀ x, x ∈ z → Role.legal d (g x) := fun _ _ => p.usable _ _
  obtain ⟨i,set,blank,assure⟩ := q.install short narrow free.nodup
    (Nat.le_of_eq free.size) inPool g safe
  obtain ⟨j,limit,no⟩ := avoid p.pos p.wide (Z i)
  obtain ⟨x,hx,ix⟩ := found j (by rwa [free.size])
  have mark : q.designated i (ext x) (q.name x) := by
    apply assure _ (List.mem_map.mpr ⟨x,hx,rfl⟩)
    intro y hy close
    have same : x=y := by
      by_cases eq : x=y
      · exact eq
      exact False.elim (sep x y (free.sub _ hx) (free.sub _ hy) eq _ close
        (hit _ (free.sub _ hy)).1)
    exact congrArg q.name same.symm
  obtain ⟨_,neq,compare⟩ := hit x (free.sub _ hx)
  obtain ⟨b,y,v,hb,hy,hv,close⟩ := compare i mark
  have src : source x ∈ pool :=
    List.mem_append.mpr (Or.inl (List.mem_append.mpr
      (Or.inr (List.mem_map.mpr ⟨x,hx,rfl⟩))))
  have absent : source x ∉ z := fun h => neq (free.free _ _ hx h (Or.inl rfl)).symm
  rw [blank _ src absent] at hb
  have b0 : b=0 := hb
  rw [b0,Int.zero_add] at close
  have role : q.role i x=Role.mask (chosen d R (sub x=some x) j) := by
    rw [set _ hx]
    simp [g,ix]
  rw [role] at hy
  by_cases self : sub x=some x
  · unfold subLeft at hv
    rw [self] at hv
    change Role.left d (q.role i x) v at hv
    rw [role] at hv
    exact False.elim (no (p.double self hv hy close))
  · have zero : v=0 := by
      unfold subLeft at hv
      cases eq : sub x with
      | none => rw [eq] at hv; exact hv
      | some a =>
        have ap : a ∈ pool := List.mem_append.mpr
          (Or.inr (List.mem_filterMap.mpr ⟨x,hx,eq⟩))
        have az : a ∉ z := by
          intro ha
          exact self ((free.free _ _ hx ha (Or.inr eq)).symm ▸ eq)
        rw [eq] at hv
        change Role.left d (q.role i a) v at hv
        rw [blank a ap az] at hv
        exact hv
    rw [zero,Int.sub_zero] at close
    exact False.elim (no (p.single self hy close))

variable {I : Type}

structure Receipt (A Λ : Type) where
  ext : Λ
  w : A
  u : A
  k : Option A

/-- Apply separation to arbitrarily chosen candidates on a common
underlying total. No bound on the size of the candidate type is used. -/
theorem loss (p : Size d R) (test : I → Λ → Prop)
    (sep : ∀ i j l m, i≠j → test i l → test j m → q.separated l m)
    (Z : Slot F B C M d → Int) :
    Small (fun i => ∃ l, test i l ∧ q.crowded R l Z) 69 := by
  classical
  apply Small.build
  intro l nd all
  by_cases short : l.length≤69
  · exact short
  obtain ⟨i0,first⟩ := List.length_pos_iff_exists_mem.mp (show 0<l.length by omega)
  obtain ⟨e0,_,w0,u0,k0,_⟩ := all i0 first
  have ex : ∀ i : I, ∃ t : Receipt A Λ, i ∈ l →
      test i t.ext ∧ q.witness R t.ext Z t.w t.u t.k := by
    intro i
    by_cases yes : i ∈ l
    · obtain ⟨e,h,w,u,k,r⟩ := all i yes
      exact ⟨⟨e,w,u,k⟩,fun _ => ⟨h,r⟩⟩
    · exact ⟨⟨e0,w0,u0,k0⟩,fun h => False.elim (yes h)⟩
  obtain ⟨f,get⟩ := Classical.axiomOfChoice ex
  let name := fun i => (f i).w
  have inj : ∀ i j, i ∈ l → j ∈ l → i≠j → name i≠name j := by
    intro i j ii jj neq eq
    have a := get i ii
    have b := get j jj
    have diff := sep i j _ _ neq a.1 b.1
    have x : q.near (f i).ext (q.claim (name i)) := a.2.1
    rw [eq] at x
    exact diff _ x b.2.1
  have distinct : (l.map name).Nodup :=
    List.pairwise_map.mpr (List.Pairwise.imp_of_mem (fun a b => inj _ _ a b) nd)
  have pre : ∀ x : A, ∃ i : I, x ∈ l.map name → i ∈ l ∧ name i=x := by
    intro x
    by_cases yes : x ∈ l.map name
    · obtain ⟨i,ii,eq⟩ := List.mem_map.mp yes
      exact ⟨i,fun _ => ⟨ii,eq⟩⟩
    · exact ⟨i0,fun h => False.elim (yes h)⟩
  obtain ⟨g,back⟩ := Classical.axiomOfChoice pre
  have cap : (l.map name).length≤69 := by
    apply q.separated_bound (Z:=Z) p
      (fun x => (f (g x)).ext) (fun x => (f (g x)).u) (fun x => (f (g x)).k) distinct
    · intro x y hx hy diff
      have a := back x hx
      have b := back y hy
      have ne : g x ≠ g y := fun h => diff (a.2.symm.trans ((congrArg name h).trans b.2))
      exact sep (g x) (g y) _ _ ne (get _ a.1).1 (get _ b.1).1
    · intro w hw
      have a := back w hw
      have h := (get _ a.1).2
      have e : (f (g w)).w=w := a.2
      rw [e] at h
      exact h
  simpa using cap

end Names
end GSH.Mix.Filters
