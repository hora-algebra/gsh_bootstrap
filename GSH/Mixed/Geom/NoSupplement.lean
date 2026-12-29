module

public import GSH.Mixed.Geom.MiddleActive

@[expose] public section

/-! On a high-high seam no new supplementary break is placed
by rule 2 anywhere in the protected interior. The argument is
also valid for an empty pad block. -/
set_option autoImplicit false
namespace GSH.Mixed.Geom
open GSH.Avoider GSH.High GSH.Mix.Period
open scoped Classical
noncomputable section

variable {α M V D D' : Type} {L : Nat} {g : RawScale} {T : Action α M V}
  {R : Raw α g} {s : GSH.Sites.Scale} {C : Code α M}
  {A : Timeline T R s C L D} {K : Control R} {w : Word α}
  {t u v : Tape α M D g.d} {F : Run α} {p : Prior} {i j x z : Nat}

open Tape
variable {l r : List (Run α)} {y : Run α → Prior → D}
  {U : Panel K w T t} {a b n n₂ c : Nat}

namespace HighMeeting

theorem view (h : HighMeeting K w n a b n₂)
    (text : t=K.project w T y) : MatchesAt R w t n a (K.coord w b) := by
  obtain ⟨l,p,r,u,v,_,e,_,spot⟩ := h.seam T y
  rw [←text,List.append_assoc] at e
  exact MatchesAt.from_part e spot
    (by have := h.ordered;have := h.long;have := h.live;omega)

theorem direct_safe (h : HighMeeting K w n a a n₂) :
    ∃ l r, K.runs w=l++r ∧ (K.next w .first l).out≤n ∧ Unchanged R r n₂ := by
  obtain ⟨dl,ml,left,short,bounded⟩ := h.coverL
  obtain ⟨dr,mr,right,short₂,bounded₂⟩ := h.coverR
  obtain ⟨l,r,pos,prior,late⟩ := (K.run_valid w).cut_before
    (show Prior.first.out≤n from Nat.zero_le _)
  refine ⟨l,r,pos,prior,?_⟩
  intro F mem first
  have yes := (K.mem_runs w).mp (show F ∈ _ by rw [pos];exact List.mem_append_right _ mem)
  exact direct_count h.left h.right left (by omega)
    bounded right (by omega) bounded₂ yes first (late _ mem)

theorem direct_straight (h : HighMeeting K w n a a n₂) :
    Straight K w n n₂ := by
  obtain ⟨l,r,pos,prior,safe⟩ := h.direct_safe
  have valid := K.run_valid w
  rw [pos] at valid
  have c (j : Nat) (l' : n≤j) (r' : j≤n₂) :
      K.coord w j+K.loss w .first l=j := by
    have e := K.coord_add w j
    rw [pos,K.drift_append,valid.split.1.drift_loss (by omega),
      safe.no_drift K w _ r',Nat.add_zero] at e
    exact e
  refine ⟨h.live,?_⟩
  intro i lo hi
  have := c i lo hi
  have := c n (by omega) (by omega)
  omega

theorem no_bridge (h : HighMeeting K w n a b n₂)
    (text : t=K.project w T y) (act : U.Actual y) (active : U.frame.kind≠.passive)
    (before : K.coord w b+n<U.stop+a) (after : U.stop+4*g.d≤K.coord w n₂) :
    ¬bridge T R.letter t U.stop := by
  have read := h.view text
  have := h.long
  have := h.live
  rcases high_join h.phase (by omega) h.ordered h.pads h.left h.right with e|⟨l,r,B,q,z⟩
  · subst b
    by_cases late : a+2*g.d≤U.date
    · exact act.no_bridge_right h.coverR active late after
    have := act.coords
    have fix := h.direct_straight.fix
    have pos := h.placed
    have := fix a pos (by omega)
    have reach : n≤U.date := by
      by_cases prior : U.date≤n
      · have := K.coord_mono w prior
        omega
      omega
    have := h.left.before_active active (by omega)
    have := U.ok.inner
    have := U.leave
    have := fix U.date reach (by omega)
    exact Panel.no_bridge_left h.left read (by omega) active (by omega) reach (by omega)
  obtain ⟨dl,ml,left,short,bounded⟩ := h.coverL
  obtain ⟨dr,mr,right,short₂,bounded₂⟩ := h.coverR
  have eq := z.seam (z.protect right short₂ (by omega) (Nat.le_refl _))
  unfold Join.contact at eq
  exact z.no_bridge act active read (by omega) (z.protect_left left short bounded h.placed)
    h.coverR before after

end HighMeeting
end
end GSH.Mixed.Geom
