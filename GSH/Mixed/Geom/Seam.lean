module

public import GSH.Mixed.Geom.RightTrace

@[expose] public section

/-! The receiving coordinate is canonical, independent of the
step witnesses used in locating an arbitrary physical pad list. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}


variable {a b n n₂ : Nat} {l r : List (Run α)}
  {B : Group α} {q : List (Group α)} {y : Run α → Prior → D}

theorem HighJoin.seam (h : HighJoin K w l r B q a b) (safe : Unchanged R r b) :
    (K.coord w b:Int)=Join.contact K w l a := by
  have := h.suffix safe (Nat.le_refl b) (Nat.le_refl b)
  rw [h.join.displacement]
  unfold Join.contact
  omega

theorem HighMeeting.seam (h : HighMeeting K w n a b n₂)
    (T : Action α M V) (y : Run α → Prior → D) :
    ∃ l p r u v, Join K w l p r a b ∧
      Tape.letters (K.project w T y)=u++part w n a++part w b n₂++v ∧
      Join.contact K w l a=(K.coord w b:Int) ∧ K.coord w b=u.length+(a-n) := by
  obtain ⟨dl,ml,left,short,bounded⟩ := h.coverL
  obtain ⟨dr,mr,right,short₂,bounded₂⟩ := h.coverR
  have := h.long
  have := h.live
  rcases high_join h.phase (by omega) h.ordered h.pads h.left h.right with e|⟨l,r,B,q,z⟩
  · subst b
    have ok := K.run_valid w
    obtain ⟨l,r,pos,prior,late⟩ := ok.cut_before (show Prior.first.out≤n from Nat.zero_le _)
    rw [pos] at ok
    have safe : Unchanged R r n₂ := by
      intro F mem first
      have yes := (K.mem_runs w).mp (show F ∈ _ by rw [pos];exact List.mem_append_right _ mem)
      exact direct_count h.left h.right left (by omega)
        bounded right (by omega) bounded₂ yes first (late _ mem)
    have inward := h.placed
    have c := K.coord_add w a
    rw [pos,K.drift_append,ok.split.1.drift_loss (by omega),
      safe.no_drift K w _ (by omega),Nat.add_zero] at c
    have full := h.live
    obtain ⟨v,eq⟩ := safe.letters ok.split.2 full T y (by omega)
    let u := Tape.letters (K.interval w T y .first l n)
    refine ⟨l,[],r,u,v,Join.direct pos a,?_,by unfold Join.contact;omega,?_⟩
    · unfold u
      rw [Control.project,pos,Control.interval_append,Tape.letters_append,eq,
        ←part_append w prior (show n≤n₂ by omega),←part_append w inward (show a≤n₂ by omega),
        Control.interval,Tape.letters_append,Tape.letters_plain]
      simp only [List.append_assoc]
    have size := ok.split.1.interval_length T y prior (show n≤w.length by omega)
    simp only [show Prior.first.out=0 from rfl,Nat.zero_add] at size
    unfold u
    omega
  obtain ⟨u,v,eq,contact⟩ := z.spelling left short bounded h.placed right short₂
    bounded₂ h.long h.live T y
  have e := z.seam (z.protect right short₂ (by omega) (Nat.le_refl _))
  exact ⟨_,_,_,u,v,z.join,eq,e.symm,by omega⟩

end
end GSH.Mixed.Geom
