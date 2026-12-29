module

public import GSH.FineSignal.Forbidden

@[expose] public section

/-!
Agreement verifies the fine signal itself, without needing
to verify the projected residue on an active trial. Conversely
every admissible label admits all phases in every band.
-/
set_option autoImplicit false
namespace GSH.FineSignal.Scale
open Ordinary Pack

variable {L H : Type} {r : Int} {m : Nat}
variable (S : Scale L H m r)

noncomputable def proposed (p : S.View) (a : L) :=
  match p with
  | .inl (_,k) => S.A.signal (S.read k) a
  | .inr (i,j) => S.signal ((i.val:Int)+j.val) a

variable {S} {l : L} {k : S.Pin} {a b z : Int}

theorem verified {p : S.View} {t} (h : S.Left p t a) (g : S.Right p t b)
    (l : L) : S.signal (a+b) l ↔ S.proposed p l := by
  rcases p with ⟨e,k⟩|⟨i,j⟩
  · cases t with
    | none => exact False.elim h
    | some t =>
      obtain ⟨_,x,lx,ea,cl⟩ := h
      obtain ⟨_,y,u,v,ry,eb,cr,_⟩ := g
      have same : (a+b)%S.N=(S.left t x+S.right t y u v)%S.N := by
        rw [Int.add_emod,ea,eb,←Int.add_emod]
      rw [signal,S.same same,(diagonal lx ry).2]
      exact Scheme.verified lx.1 ry.1 cl cr
  · cases t with
    | some _ => exact False.elim h
    | none =>
      change i=S.pin a at h;change j=S.pin b at g
      subst i j
      change S.A.signal (S.decode (a+b)) _ ↔ S.A.signal (S.decode (((S.pin a).val:Int)+(S.pin b).val)) _
      rw [pinned,pinned,S.same (Int.add_emod ..).symm]

theorem direct {t u} (h : S.Left (.inl (l,k)) t a) (g : S.Right (.inl (l,k)) u b)
    (d : t≠u) (near : Close S.N r (a+b) z) : S.signal z l := by
  cases t with
  | none => exact False.elim h
  | some t =>
    cases u with
    | none => exact False.elim g
    | some t' =>
      obtain ⟨le,x,lx,ea,_⟩ := h
      obtain ⟨ri,y,p,q,ry,eb,_⟩ := g
      have n : t≠t' := fun eq => d (congrArg some eq)
      rw [←le]
      exact Scheme.unequal n (le.trans ri.symm) lx.1 ry.1
        (carry ((repL lx).replace ea) ((repR ry).replace eb) near)

theorem chosen {t : S.T} {x y : S.X} {u v : Int}
    (lb : S.A.label t=l) (left : S.Lhs t x) (right : S.Rhs t y u v)
    (actual : S.left t x+S.right t y u v=z)
    (α : a%S.N=S.left t x%S.N) (β : b%S.N=S.right t y u v%S.N)
    (ok : S.admissible z l) :
    S.Left (.inl (l,S.pin z)) (some t) a ∧ S.Right (.inl (l,S.pin z)) (some t) b := by
  have d := (diagonal left right).2
  rw [actual] at d
  have seen := S.readPin z
  rw [d] at seen
  have allow (e) (h : S.A.preliminary (valSum x y)=some (e,e)) :
      S.A.owner e≠S.A.group t := by
    unfold Scheme.group
    rw [lb]
    exact ok e (d.symm ▸ h)
  obtain ⟨l',r'⟩ := Scheme.intended left.1 right.1 allow
  refine ⟨⟨lb,x,left,α,by rw [seen];exact l'⟩,
    lb,y,u,v,right,β,by rw [seen];exact r',?_⟩
  intro e away
  have n : e≠S.A.group t := by unfold Scheme.group;rw [lb];exact away
  rw [seen]
  exact (Scheme.exactL left.1.2 n (S.A.extra y) true).symm

end GSH.FineSignal.Scale
