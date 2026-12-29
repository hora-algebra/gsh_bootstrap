module

public import GSH.Mixed.Restore

@[expose] public section

/-!
Only numerical readings after the installed prefix are charged.
All geometric inquiries concern the full prefix.
-/
set_option autoImplicit false
namespace GSH.Mixed.Cold.Round
open Geom Avoider
open scoped Classical
noncomputable section

variable {α M D V Q J : Type} {d : Nat}
variable {A : Round (Symbol α M D d) Q J V} {T : Action α M V}
variable {legal : Tape α M D d → Prop}
variable {x y p : Tape α M D d} {q : Resume (Symbol α M D d) Q}

theorem Earlier.seated (early : A.restored.Earlier T q x y)
    (positive : x≠[]) (origin : A.seat p (x++y)=q) :
    (A.answer (p++x) y).map (fun e => e.charge) =
      some (A.restored.step q x y).charge ∧
    ∀ u, (A.restored.step q x y).fresh=some u → A.seat (p++x) y=u := by
  induction x using snoc with
  | nil => contradiction
  | append_singleton l a _ => exact seat_arrival (early.strict rfl) origin

theorem Earlier.now (early : A.restored.Earlier T q x y)
    (positive : x≠[]) (origin : A.seat p (x++y)=q)
    (ok : legal (p++(x++y))) :
    (A.query legal).instant (p++x) y=some (A.restored.step q x y).charge := by
  rw [←List.append_assoc] at ok
  have seen := (early.seated positive origin).1
  simpa only [query,ite_eq_left ok] using seen

theorem Earlier.past (early : A.restored.Earlier T q x y)
    (origin : A.seat p (x++y)=q) (ok : legal (p++(x++y)))
    {t z : Tape α M D d} (eq : x=t++z) (positive : z≠[]) :
    Quiet (A.query legal) T p t := by
  intro l r e n
  have ee : x=l++(r++z) := by rw [eq,e,List.append_assoc]
  have nr : r++z≠[] := fun bad => positive (List.append_eq_nil_iff.mp bad).2
  have prior : A.restored.Earlier T q l ((r++z)++y) := by
    intro b c split small _
    rw [←List.append_assoc c]
    exact early b (c++(r++z)) (by rw [ee,split,List.append_assoc]) small
      (fun bad => nr (List.append_eq_nil_iff.mp bad).2)
  have value := (early _ _ ee n nr).2
  rw [ee,List.append_assoc l] at origin ok
  exact ⟨_,(prior.now n origin ok).trans (congrArg some value)⟩

theorem Visible.after {v : V} (matchSite : A.restored.Visible T q x y v)
    (origin : A.seat p (x++y)=q) (ok : legal (p++(x++y))) :
    Pulse (A.query legal) T p x v := by
  rcases matchSite with z|⟨ne,early,charge⟩
  · exact .inl z
  have result := (early.now ne origin ok).trans (congrArg some charge)
  induction x using snoc with
  | nil => contradiction
  | append_singleton l a _ =>
    exact .inr ⟨l,a,y,rfl,early.past origin ok rfl (by simp),result⟩

theorem Visible.resume {v : V} (matchSite : A.restored.Visible T q x y v)
    (ne : x≠[]) (origin : A.seat p (x++y)=q) {r}
    (land : (A.restored.step q x y).fresh=some r) : A.seat (p++x) y=r := by
  rcases matchSite with ⟨eq,_⟩|⟨_,early,_⟩
  · contradiction
  exact (early.seated ne origin).2 r land

end
end GSH.Mixed.Cold.Round
