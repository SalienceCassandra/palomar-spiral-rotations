module

public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.ByContra
public import Mathlib.Tactic.IntervalCases

/-!
# Fixed probes for all 360 shifts

The explicit construction has 360 different words. For the lower bound,
each residue class of probes modulo 3 must distinguish several families
of six shifts. Sorting that class by two more residues forces at least
14 probes in each of the three classes.
-/

@[expose] public section

namespace ElasticSpiral.Charts

/-- A light at position h is on if at least one of 36, 24, 20 and 45 divides h.
Each divisor divides 360, so the same rule applies across the end of the cycle. -/
def mask (h : ℕ) : Bool := h%36 == 0 || h%24 == 0 || h%20 == 0 || h%45 == 0

end ElasticSpiral.Charts

namespace ElasticSpiral.Uniform

/-- The same finite set S of probe indices is used for every unknown shift.
If shifts a and b in 0 through 359 yield equal bits at every probe, they must coincide.
Indices in S can be any natural numbers, even larger than one period. -/
def separates (S : Finset ℕ) : Prop :=
  ∀ a b : ℕ, a < 360 → b < 360 → (∀ i ∈ S, ElasticSpiral.Charts.mask (i+a) =
    ElasticSpiral.Charts.mask (i+b)) → a = b

open ElasticSpiral.Charts

/-! ## The 42 indices and their answer words -/

/-- Six inclusive intervals of probe positions. -/
def probes : List ℕ :=
  [0,1,2,3,4,5,6,7,8,12,13,14,15,16,17,18,19,20,24,25,26,33,34,35,
   39,40,41,42,43,44,45,46,47,51,52,53,54,55,56,57,58,59]

theorem size : probes.length = 42 ∧ probes.Nodup ∧ ∀ i ∈ probes, i < 360 := by
  decide +kernel

/-- Encode the 42 binary readings as one natural number. -/
def key (h : ℕ) : ℕ :=
  (probes.map (fun i => mask (h + i))).foldl (fun n b => 2 * n + b.toNat) 0

def words : List ℕ := (List.range 360).map key

set_option maxRecDepth 64000 in
set_option maxHeartbeats 3000000 in
theorem separated : words.Nodup := by
  decide +kernel

theorem card : probes.toFinset.card = 42 :=
  (List.toFinset_card_of_nodup size.2.1).trans size.1

theorem covers : ∀ a b : ℕ, a < 360 → b < 360 →
    (∀ i ∈ probes.toFinset, mask (i+a) = mask (i+b)) → a = b := by
  intro a b ha hb h
  apply List.inj_on_of_nodup_map (f := key) (l := List.range 360) separated
    (List.mem_range.mpr ha) (List.mem_range.mpr hb)
  unfold key
  congr 1
  apply List.map_congr_left
  intro i hi
  simpa only [Nat.add_comm i a, Nat.add_comm i b] using h i (List.mem_toFinset.mpr hi)

/-! ## Distinguishing the six possible pairs -/

section

def sixTest (A B : Finset ℕ) (P : ℕ → Fin 2) (T U : ℕ → Fin 3) : Prop :=
  ∀ p q : Fin 2, ∀ t u : Fin 3,
  (∀ i ∈ A, (p = P i ∨ t = T i) ↔ (q = P i ∨ u = T i)) →
  (∀ i ∈ B, (t = U i ↔ u = U i)) → p = q ∧ t = u

private theorem singleton {A : Finset ℕ} (h : A.card ≤ 1) : ∃ i : ℕ, ∀ j ∈ A, j = i := by
  by_cases e : A = ∅
  · exact ⟨0,by simp [e]⟩
  obtain ⟨i,w⟩ := Finset.ne_empty_iff_nonempty.mp e
  exact ⟨i, fun j a => Finset.card_le_one.mp h _ a _ w⟩

private theorem pair {A : Finset ℕ} (h : A.card ≤ 2) : ∃ i j : ℕ, ∀ k ∈ A, k = i ∨ k = j := by
  by_cases t : A.card = 2
  · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp t
    exact ⟨i,j,by simp⟩
  obtain ⟨i,w⟩ := singleton (A:=A) (by omega)
  exact ⟨i,i,fun k a => .inl (w k a)⟩

/- Two OR tests plus one ternary singleton test always collide on the six states. -/
set_option maxHeartbeats 1200000 in
private theorem collision : ∀ a b : Fin 2, ∀ x y z : Fin 3,
    ∃ p q : Fin 2, ∃ t u : Fin 3, ¬ (p = q ∧ t = u) ∧
      ((p = a ∨ t = x) ↔ (q = a ∨ u = x)) ∧
      ((p = b ∨ t = y) ↔ (q = b ∨ u = y)) ∧ (t = z ↔ u = z) := by
  decide +kernel

variable {A B : Finset ℕ} {P : ℕ → Fin 2} {T U : ℕ → Fin 3}

theorem two_OR (s : sixTest A B P T U) : 2 ≤ A.card := by
  by_contra! h
  obtain ⟨i,w⟩ := singleton (A:=A) (by omega)
  have e := s 0 1 (T i) (T i) (by
    intro j m
    rw [w j m]
    simp) (fun _ _ => Iff.rfl)
  exact (by decide : (0 : Fin 2) ≠ 1) e.1

theorem scarce (s : sixTest A B P T U) (h : A.card ≤ 2) : 2 ≤ B.card := by
  by_contra! b
  obtain ⟨i,j,w⟩ := pair h
  obtain ⟨k,f⟩ := singleton (A:=B) (by omega)
  obtain ⟨p,q,t,u,n,e,g,d⟩ := collision (P i) (P j) (T i) (T j) (U k)
  apply n
  apply s
  · intro l v
    rcases w l v with rfl|rfl
    · exact e
    · exact g
  · intro l v
    rw [f l v]
    exact d

private theorem two_active (s : sixTest A B P T U) (empty : B = ∅) (p : Fin 2) :
    2 ≤ (A.filter (fun i => p ≠ P i)).card := by
  by_contra! h
  obtain ⟨i,b⟩ := singleton (A:=A.filter (fun i => p ≠ P i)) (by omega)
  have aux : ∀ a : Fin 3, ∃ t u : Fin 3, t ≠ u ∧ t ≠ a ∧ u ≠ a := by decide
  obtain ⟨t,u,n,x,y⟩ := aux (T i)
  apply n
  refine (s p p t u ?_ (by simp [empty])).2
  intro j w
  by_cases e : p = P j
  · simp [e]
  rw [b j (Finset.mem_filter.mpr ⟨w,e⟩)]
  simp [x,y]

theorem four_OR (s : sixTest A B P T U) (empty : B = ∅) : 4 ≤ A.card := by
  have a := two_active s empty 0
  have b := two_active s empty 1
  have d : Disjoint (A.filter (fun i => (0 : Fin 2) ≠ P i))
      (A.filter (fun i => (1 : Fin 2) ≠ P i)) := by
    apply Finset.disjoint_left.mpr
    intro i x y
    have u := (Finset.mem_filter.mp x).2
    have v := (Finset.mem_filter.mp y).2
    omega
  have n := Finset.card_union_of_disjoint d
  have z := Finset.card_le_card (Finset.union_subset
    (Finset.filter_subset (fun i => (0 : Fin 2) ≠ P i) A)
    (Finset.filter_subset (fun i => (1 : Fin 2) ≠ P i) A))
  omega

end

/-! ## Restricting the mask to six shifts spaced by 60

For each residue r modulo 3, write i = r + 3j. The group of i is
j modulo 4 and the color of i is j modulo 5. For every choice (g,c)
a six-shift family forces a six-state test on the group outside the
selected color and the color outside the selected group.
-/

def grp (i : ℕ) := i / 3 % 4
def col (i : ℕ) := i / 3 % 5
def fiber (S : Finset ℕ) (r : ℕ) := S.filter fun i => i % 3 = r
def block (R : Finset ℕ) (g : ℕ) := R.filter fun i => grp i = g
def color (R : Finset ℕ) (c : ℕ) := R.filter fun i => col i = c
def inside (R : Finset ℕ) (g c : ℕ) := (block R g).filter fun i => col i ≠ c
def outside (R : Finset ℕ) (g c : ℕ) := (color R c).filter fun i => grp i ≠ g

private def base (r g c : ℕ) := 360 - (r + 3*(5*g+16*c))
private def offset (z : ℕ) (p : Fin 2) (t : Fin 3) := (z+180*p.val+240*t.val)%360

private def parity (x : ℕ) : Fin 2 := ⟨x / 12 % 2, by omega⟩
private def first (x : ℕ) : Fin 3 := ⟨x / 12 % 3, by omega⟩
private def second (x : ℕ) : Fin 3 := ⟨2*(x / 15) % 3, by omega⟩

private def bit (x : ℕ) (p : Fin 2) (t : Fin 3) :=
  (12 ∣ x ∧ (p = parity x ∨ t = first x)) ∨ 20 ∣ x ∨ (15 ∣ x ∧ t = second x)

set_option maxHeartbeats 1200000 in
private theorem formula (i z : ℕ) (p : Fin 2) (t : Fin 3) :
    mask (i + offset z p t) = true ↔ bit (i+z) p t := by
  simp only [mask, Bool.or_eq_true, beq_iff_eq, offset, bit, parity, first, second, Fin.ext_iff]
  have a : (i + (z + 180*p.val + 240*t.val)%360)%36 = 0 ↔
      12 ∣ (i+z) ∧ t.val = (i+z) / 12 % 3 := by omega
  have b : (i + (z + 180*p.val + 240*t.val)%360)%24 = 0 ↔
      12 ∣ (i+z) ∧ p.val = (i+z) / 12 % 2 := by omega
  have d : (i + (z + 180*p.val + 240*t.val)%360)%20 = 0 ↔
      20 ∣ (i+z) := by omega
  have e : (i + (z + 180*p.val + 240*t.val)%360)%45 = 0 ↔
      15 ∣ (i+z) ∧ t.val = 2*((i+z) / 15) % 3 := by omega
  rw [a,b,d,e]
  simp only [← and_or_left,or_assoc]
  exact or_congr (and_congr Iff.rfl or_comm) Iff.rfl

private theorem classify {r g c i : ℕ} (lr : r < 3) (lg : g < 4) (lc : c < 5)
    (p q : Fin 2) (t u : Fin 3)
    (a : i % 3 = r → grp i = g → col i ≠ c →
        ((p = parity (i+base r g c) ∨ t = first (i+base r g c)) ↔
         (q = parity (i+base r g c) ∨ u = first (i+base r g c))))
    (b : i % 3 = r → col i = c → grp i ≠ g →
        (t = second (i+base r g c) ↔ u = second (i+base r g c))) :
    bit (i+base r g c) p t ↔ bit (i+base r g c) q u := by
  let x := i+base r g c
  have m : 12 ∣ x ↔ i % 3 = r ∧ grp i = g := by unfold x base grp; omega
  have n : 15 ∣ x ↔ i % 3 = r ∧ col i = c := by unfold x base col; omega
  have v : 12 ∣ x → 15 ∣ x → 20 ∣ x := by omega
  change bit x p t ↔ bit x q u
  unfold bit
  by_cases j : 12 ∣ x
  · obtain ⟨d,e⟩ := m.mp j
    by_cases y : 15 ∣ x
    · simp [v j y]
    · have w := a d e (fun k => y (n.mpr ⟨d,k⟩))
      simp only [j,y,true_and,false_and,or_false]
      exact or_congr w Iff.rfl
  · by_cases y : 15 ∣ x
    · obtain ⟨d,e⟩ := n.mp y
      have w := b d e (fun k => j (m.mpr ⟨d,k⟩))
      simp only [j,y,true_and,false_and,false_or]
      exact or_congr Iff.rfl w
    · simp [j,y]

/-- Every separating probe set induces the stated six-state problem in each fiber. -/
theorem local_test {S : Finset ℕ} (s : separates S) {r g c : ℕ}
    (lr : r < 3) (lg : g < 4) (lc : c < 5) :
    ∃ P T U, sixTest (inside (fiber S r) g c) (outside (fiber S r) g c) P T U := by
  let z := base r g c
  refine ⟨fun i => parity (i+z), fun i => first (i+z), fun i => second (i+z), ?_⟩
  intro p q t u a b
  have h : offset z p t = offset z q u := by
    apply s (offset z p t) (offset z q u) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    intro i v
    rw [Bool.eq_iff_iff,formula i z p t,formula i z q u]
    apply classify lr lg lc
    · intro e f j
      exact a i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨v,e⟩,f⟩,j⟩)
    · intro e f j
      exact b i (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨v,e⟩,f⟩,j⟩)
  unfold offset at h
  omega

/-! ## Counting probes in one residue class and then across all three -/

private theorem total (R : Finset ℕ) (n : ℕ) (f : ℕ → ℕ) (l : ∀ i, f i < n) :
    ∑ j ∈ Finset.range n, (R.filter (fun i => f i = j)).card = R.card := by
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [Finset.mem_range,l]

private theorem blocks_total (R : Finset ℕ) :
    (block R 0).card + (block R 1).card + (block R 2).card + (block R 3).card = R.card := by
  have h := total R 4 grp (fun _ => Nat.mod_lt _ (by decide))
  simpa [block,Finset.sum_range_succ] using h

private theorem colors_total (R : Finset ℕ) :
    (color R 0).card + (color R 1).card + (color R 2).card +
      (color R 3).card + (color R 4).card = R.card := by
  have h := total R 5 col (fun _ => Nat.mod_lt _ (by decide))
  simpa [color,Finset.sum_range_succ] using h

private theorem fibers_total (S : Finset ℕ) :
    (fiber S 0).card + (fiber S 1).card + (fiber S 2).card = S.card := by
  have h := total S 3 (fun i => i % 3) (fun _ => Nat.mod_lt _ (by decide))
  simpa [fiber,Finset.sum_range_succ] using h

private def adequate (R : Finset ℕ) : Prop := ∀ g c : ℕ, g < 4 → c < 5 →
    ∃ P T U, sixTest (inside R g c) (outside R g c) P T U

variable {R : Finset ℕ}

private theorem strict_inside {i : ℕ} (v : i ∈ R) :
    (inside R (grp i) (col i)).card < (block R (grp i)).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ?_
  exact ⟨i,Finset.mem_filter.mpr ⟨v,rfl⟩,fun m => (Finset.mem_filter.mp m).2 rfl⟩

private theorem strict_outside {i : ℕ} (v : i ∈ R) :
    (outside R (grp i) (col i)).card < (color R (col i)).card := by
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr ?_
  exact ⟨i,Finset.mem_filter.mpr ⟨v,rfl⟩,fun m => (Finset.mem_filter.mp m).2 rfl⟩

private theorem block_bound (s : adequate R) (g : ℕ) (lg : g < 4) :
    3 ≤ (block R g).card := by
  obtain ⟨_,_,_,a⟩ := s g 0 lg (by decide)
  obtain ⟨i,h⟩ := Finset.card_pos.mp (show 0 < (inside R g 0).card from
    lt_of_lt_of_le (by decide) (two_OR a))
  obtain ⟨v,eq⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
  subst g
  obtain ⟨_,_,_,b⟩ := s (grp i) (col i) lg (Nat.mod_lt _ (by decide))
  exact Nat.lt_of_le_of_lt (two_OR b) (strict_inside v)

private theorem crowded (s : adequate R) {i : ℕ} (v : i ∈ R)
    (low : (color R (col i)).card ≤ 2) : 4 ≤ (block R (grp i)).card := by
  obtain ⟨_,_,_,a⟩ := s (grp i) (col i) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
  have j := strict_inside v
  have k := strict_outside v
  by_contra! h
  have w := scarce a (by omega)
  omega

private theorem unique_large (s : adequate R) (small : R.card ≤ 13) :
    (∀ g : ℕ, g < 4 → (block R g).card ≤ 4) ∧
    (∀ g h : ℕ, g < 4 → h < 4 → 4 ≤ (block R g).card → 4 ≤ (block R h).card → g = h) ∧
    (∃ g : ℕ, g < 4 ∧ (block R g).card ≤ 3) := by
  have a := block_bound s 0 (by decide)
  have b := block_bound s 1 (by decide)
  have c := block_bound s 2 (by decide)
  have d := block_bound s 3 (by decide)
  have n := blocks_total R
  refine ⟨?_,?_,?_⟩
  · intro g hg
    interval_cases g <;> omega
  · intro g h hg hh
    interval_cases g <;> interval_cases h <;> omega
  · by_cases a' : (block R 0).card ≤ 3
    · exact ⟨0,by decide,a'⟩
    · exact ⟨1,by decide,by omega⟩

private theorem color_bound (s : adequate R) (small : R.card ≤ 13)
    (c : ℕ) (lc : c < 5) : 3 ≤ (color R c).card := by
  by_contra! low
  obtain ⟨upper,unique,g,lg,sg⟩ := unique_large s small
  obtain ⟨_,_,_,test⟩ := s g c lg lc
  have nonempty : (outside R g c).Nonempty := by
    apply Finset.ne_empty_iff_nonempty.mp
    intro empty
    have z := four_OR test empty
    have b : (inside R g c).card ≤ (block R g).card := Finset.card_filter_le _ _
    omega
  obtain ⟨i,h⟩ := nonempty
  obtain ⟨v,e⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp h).1
  subst c
  have y := crowded s v (by omega)
  have li : grp i < 4 := Nat.mod_lt _ (by decide)
  have empty : outside R (grp i) (col i) = ∅ := by
    by_contra ne
    obtain ⟨j,w⟩ := Finset.ne_empty_iff_nonempty.mp ne
    obtain ⟨q,d⟩ := Finset.mem_filter.mp w
    obtain ⟨m,f⟩ := Finset.mem_filter.mp q
    have x := crowded s m (by rw [f]; omega)
    exact d (unique _ _ (Nat.mod_lt _ (by decide)) li x y)
  obtain ⟨_,_,_,t⟩ := s (grp i) (col i) li lc
  have x := four_OR t empty
  have z := strict_inside v
  have l := upper _ li
  omega

theorem class_bound {S : Finset ℕ} (s : separates S) (r : ℕ) (lr : r < 3) :
    14 ≤ (fiber S r).card := by
  have h : adequate (fiber S r) := fun _ _ lg lc => local_test s lr lg lc
  by_contra! bad
  have z := color_bound h (by omega)
  have n := colors_total (fiber S r)
  have a := z 0 (by decide)
  have b := z 1 (by decide)
  have c := z 2 (by decide)
  have d := z 3 (by decide)
  have e := z 4 (by decide)
  omega

theorem lower {S : Finset ℕ} (s : separates S) : 42 ≤ S.card := by
  have n := fibers_total S
  have a := class_bound s 0 (by decide)
  have b := class_bound s 1 (by decide)
  have c := class_bound s 2 (by decide)
  omega

/-- Among all fixed probe sets distinguishing the 360 shifts, some set has size
42 and every such set has size at least 42. -/
theorem minimum : IsLeast {n : ℕ | ∃ S : Finset ℕ, separates S ∧ S.card = n} 42 := by
  refine ⟨⟨_,covers,card⟩,?_⟩
  rintro _ ⟨S,s,rfl⟩
  exact lower s

end ElasticSpiral.Uniform
