module

public import GSH.Mixed.Geom.Steps
public import GSH.Mixed.Geom.HighSpelling

@[expose] public section

/-! All deleted turns lie weakly before the physical right end
of a chain. Thus even the natural erasure coordinate at that end,
and throughout the protected right strip, is the joined coordinate. -/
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
  {B : Group α} {q : List (Group α)}

theorem Group.Chain.drift (h : Group.Chain K w B q) (ready : B.run.Ready K w p)
    (enter : p.out≤B.first R) (past : Group.endAt R B q≤x) :
    K.drift w x p (Group.runs B q) = K.loss w p (Group.runs B q) := by
  have valid := h.valid ready
  induction h generalizing p with
  | @final B a s =>
    change B.last R≤x at past
    have := (a.ports s enter).2
    have := ready.erase_length
    rw [Group.runs,List.map_nil,Control.drift,Control.loss,Control.drift,Control.loss]
    omega
  | @cons B Q l m s free many h ih =>
    have short := show B.x+B.y<g.period by unfold Group.Small at s;have := K.scales;omega
    have pass := m.next many short enter free ready
    have step := ready.after_ready m.right.1 m.earlier
    have after := ih step pass past (h.valid step)
    have := (m.left.ports s enter).2
    have := ready.erase_length
    have := m.junction
    have := m.right.bounds
    have := h.extent
    change Group.endAt R Q l≤x at past
    change K.drift w x p (B.run::Group.runs Q l) = K.loss w p (B.run::Group.runs Q l)
    rw [Control.drift,Control.loss,after]
    omega

theorem Unchanged.no_drift (safe : Unchanged R r n₂) (K : Control R)
    (w : Word α) (p : Prior) (early : x≤n₂) : K.drift w x p r=0 := by
  induction r generalizing p with
  | nil => rfl
  | cons F r ih =>
    rw [Control.drift,ih (fun _ h => safe _ (List.mem_cons_of_mem _ h))]
    by_cases start : F.start R<n₂
    · have zero : (F.plan K w p).del K=0 := Plan.del_lt (safe _ (by simp) start)
      rw [zero,Nat.zero_mul,Nat.zero_min,Nat.zero_add]
    have : F.start R≤F.input R p := F.pos_start _ _
    omega

structure Straight (K : Control R) (w : Word α) (a b : Nat) : Prop where
  live : b≤w.length
  fix : ∀ x, a≤x → x≤b → K.coord w x+a=K.coord w a+x

theorem HighJoin.suffix (h : HighJoin K w l r B q a b)
    (guard : Unchanged R r n₂) (past : b≤x) (early : x≤n₂) :
    K.coord w x + K.loss w .first (l++Group.runs B q)=x := by
  have valid := K.run_valid w
  rw [h.order] at valid
  have e : Group.endAt R B q≤x := Nat.le_trans (Nat.le_of_eq h.last) past
  have f : (K.next w .first l).out≤x := by
    have := h.enter
    have := h.chain.extent
    have := h.list.good.bounds
    omega
  have c := K.coord_add w x
  rw [h.order,K.drift_append,guard.no_drift K w _ early,Nat.add_zero,K.drift_append,
    valid.split.1.split.1.drift_loss f,h.chain.drift h.step h.enter e,←K.loss_append] at c
  exact c

theorem HighMeeting.straight (h : HighMeeting K w n a b n₂) :
    Straight K w b n₂ := by
  obtain ⟨dl,ml,left,short,bounded⟩ := h.coverL
  obtain ⟨dr,mr,right,short₂,bounded₂⟩ := h.coverR
  have := h.long
  have := h.live
  refine ⟨h.live,?_⟩
  intro x past early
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
    have c (j : Nat) (l' : a≤j) (r' : j≤n₂) :
        K.coord w j+K.loss w .first l=j := by
      have := h.placed
      have e := K.coord_add w j
      rw [pos,K.drift_append,ok.split.1.drift_loss (by omega),
        safe.no_drift K w _ r',Nat.add_zero] at e
      exact e
    have := c a (by omega) (by omega)
    have := c x past early
    omega
  have guard := z.protect right short₂ bounded₂ (by omega)
  have := z.suffix guard (Nat.le_refl _) (by omega)
  have := z.suffix guard past early
  omega

end
end GSH.Mixed.Geom
