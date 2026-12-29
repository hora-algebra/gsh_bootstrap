module

public import GSH.Compare.Charge

@[expose] public section

/-!
An ordered list for the comparison places, general prefix facts
and identification with the arithmetic gate digits of Chapter 15.
-/
set_option autoImplicit false
namespace GSH.Panes
noncomputable section
open Classical Pack

variable {I : Type} (b : Base I) {i : I} {l u v : List I}

theorem order_app (u v : List I) :
    order b (u++v)=order b u*order b v := by
  induction u with
  | nil => simp [order]
  | cons i u h => simp [order,h,Int.mul_assoc]

theorem value_app (u v : List I) (x : Vec I) :
    value b x (u++v)=value b x u+order b u*value b x v := by
  induction u with
  | nil => simp [order,value]
  | cons i u h => simp only [List.cons_append,order,value,h,Int.mul_add,Int.mul_assoc,Int.add_assoc]

theorem value_eq {x y : Vec I} (e : ∀ i∈l, x i=y i) : value b x l=value b y l := by
  induction l with
  | nil => rfl
  | cons i l h =>
    rw [value,value,e i (.head _),h (fun i k => e i (.tail _ k))]

theorem exists_place (h : i∈l) :
    ∃ w, 0<w ∧ ∀ x, unpack b l x i=x/w%b.B i := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    by_cases e : i=j
    · subst j
      exact ⟨1,Int.zero_lt_one,by intro x;simp [unpack]⟩
    · obtain ⟨w,p,d⟩ := ih ((List.mem_cons.mp h).resolve_left e)
      refine ⟨b.B j*w,Int.mul_pos (b.pos _) p,?_⟩
      intro x
      simp only [unpack,e,↓reduceIte,d,Mix.Gates.nested_floor (b.pos j) p]

theorem in_front {x y : Int} (h : i∈u)
    (e : x%order b u=y%order b u) :
    unpack b (u++v) x i=unpack b (u++v) y i := by
  induction u generalizing x y with
  | nil => simp at h
  | cons j l ih =>
    obtain ⟨a,c⟩ := Pack.split (b.pos j) (K:=order b l) e
    by_cases q : i=j
    · subst j;simp [unpack,a]
    · simp only [List.cons_append,unpack,q,↓reduceIte]
      exact ih ((List.mem_cons.mp h).resolve_left q) c

theorem suborder (h : i∈l) : b.B i≤order b l := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    rw [order]
    rcases List.mem_cons.mp h with e|e
    · subst j
      have t := Int.mul_le_mul_of_nonneg_left (show 1≤order b l from order_pos b l)
        (Int.le_of_lt (b.pos i))
      simpa using t
    · apply Int.le_trans (ih e)
      have t := Int.mul_le_mul_of_nonneg_right (show 1≤b.B j from b.pos j)
        (Int.le_of_lt (order_pos b l))
      simpa using t

structure Split (p : I → Prop) where
  a : List I
  b : List I
  nd : (a++b).Nodup
  all : ∀ i, i∈a++b
  pre : ∀ i, i∈a ↔ p i

theorem split (p : I → Prop) (h : Listed I) : Nonempty (Split p) := by
  obtain ⟨l,f⟩ := h
  obtain ⟨a,u,_,v⟩ := Count.thin (l.filter (fun i => decide (p i)))
  obtain ⟨b,w,_,z⟩ := Count.thin (l.filter (fun i => decide (¬p i)))
  have front (i : I) : i∈a ↔ p i := by simp [v,f]
  have last (i : I) : i∈b ↔ ¬p i := by simp [z,f]
  refine ⟨a,b,List.nodup_append.mpr ⟨u,w,?_⟩,?_,front⟩
  · intro i h j k e
    subst j
    exact (last i).mp k ((front i).mp h)
  · intro i
    rw [List.mem_append,front,last]
    exact em _

end
end GSH.Panes

