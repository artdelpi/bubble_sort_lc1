(* begin hide *)
Require Import Arith List Lia.
Require Import Recdef.
Require Import Sorted.
Require Import Permutation.
(* end hide*)

(**
Este trabalho apresenta uma prova formal da correção do algoritmo de ordenação por borbulhamento (a função [bs] a seguir). A formalização foi feita no assistente de provas Coq. O assistente de provas Coq utiliza o sistema de Dedução Natural, o que o torna adequado para o desenvolvimento de atividades computacionais no curso de Lógica Computacional 1. O Coq permite a extração de código certificado em diversas linguagens funcionais, como Ocaml, Haskell e Scheme. *)

(** Iniciaremos definindo a função [bubble] que recebe uma lista de naturais como argumento, e percorre esta lista comparando elementos consecutivos. Chamamos este processo de borbulhamento: *)

Function bubble (l: list nat ) {measure length l} :=
  match l with
  | nil => nil
  | x::nil => x::nil
  | x::y::l =>
      if x <=? y
      then x::(bubble (y::l))
            else y::(bubble (x::l))
            end.
Proof.
  - auto.
  - auto.
Defined.

(** Observe que esta função não é estruturalmente recursiva porque, por exemplo, a lista [(x::l)] não é uma sublista da lista original [(x::y::l)]. Neste caso, utilizamos [Function] para construir esta função e precisamos fornecer a medida que decresce em cada chamada recursiva, além de provar que esta medida efetivamente decresce a cada chamada recursiva. Por exemplo, [bubble (2::1::nil)] retorna a lista [(1::2::nil)].

 *)

Eval compute in bubble (2::1::nil).

(**

<<
   = 1 :: 2 :: nil
     : list nat
>>

*)

Eval compute in bubble (3::2::1::nil).

(**

<<
    = 2 :: 1 :: 3 :: nil
     : list nat
>>

*)

(** A função principal, ou seja, o algoritmo bubble sort propriamente dito, é dada pela função [bs] abaixo que recebe uma lista de naturais como argumento:

*)

Fixpoint bs (l: list nat) :=
  match l with
  | nil => nil
  | h::l' => bubble (h::(bs l'))
  end.           
(* begin hide *)
Eval compute in (bs (1::2::nil)).
Eval compute in (bs (2 :: 1::nil)).
Eval compute in (bs (3 :: 2 :: 1::nil)).
(* end hide *)

(** Sabemos que aplicar a função [bubble] a uma lista qualquer, não necessariamente vai retornar uma lista ordenada, mas o lema [bubble_sorted] a seguir nos mostra que se o primeiro elemento é o único elemento fora de ordem em uma lista, ao aplicarmos a função [bubble], obtemos uma lista ordenada: *)

(* bubble não altera uma lista que JÁ está ordenada. *)
Lemma bubble_sorted: forall l, Sorted le l -> bubble l = l.
Proof.
  intros l H. revert H.
  functional induction (bubble l); intro H.
  - reflexivity.
  - reflexivity.
  - apply Sorted_inv in H. destruct H as [Hs _].
    rewrite (IHl0 Hs). reflexivity.
  - apply Sorted_inv in H. destruct H as [_ Hhd].
    inversion Hhd.                 (* extrai x <= y da HdRel *)
    apply Nat.leb_gt in e0.        (* e0 : y < x *)
    exfalso. lia.                  (* x<=y e y<x: contradição -> caso impossível *)
Qed.
  

(** A seguir, mostraremos que o algoritmo bubblesort (função [bs]) gera como saída uma permutação da lista de entrada. O lema a seguir nos diz que a função [bubble] também gera uma permutação da entrada: *)

(* bubble produz uma permutação da entrada. *)
Lemma bubble_perm: forall l, Permutation l (bubble l).
Proof.
  intro l. functional induction (bubble l).
  - apply perm_nil.
  - apply perm_skip. apply perm_nil.
  - apply perm_skip. apply IHl0.
  - apply perm_trans with (l' := (y :: x :: l0)).
    apply perm_swap. apply perm_skip. apply IHl0.
Qed.

(* "x é piso de l": x <= todo elemento de l. *)
Definition le_all x l := forall y, In y l -> x <= y.

(* O piso sobrevive ao bubble (porque bubble é permutação: mesmos elementos). *)
Lemma le_all_bubble : forall x l, le_all x l -> le_all x (bubble l).
Proof.
  intros x l H. unfold le_all in *.
  intros y Hy.
  apply H.
  apply Permutation_in with (l := bubble l).
  - apply Permutation_sym. apply bubble_perm.
  - exact Hy.
Qed.

(* Ponte: piso + cauda ordenada => lista ordenada. *)
Lemma le_all_cons_sorted : forall x l, le_all x l -> Sorted le l -> Sorted le (x :: l).
Proof.
  intros x l Hall Hs.
  apply Sorted_cons.
  - exact Hs.
  - destruct l as [| y l'].
    + apply HdRel_nil.
    + apply HdRel_cons. apply Hall. simpl. left. reflexivity.
Qed.

(* LEMA-CHAVE (não estava no enunciado): inserir uma cabeça e borbulhar       *)
(* preserva ordenação. É o que bs_sorted realmente precisa.                   *)
Lemma bubble_cons_sorted : forall l x, Sorted le l -> Sorted le (bubble (x :: l)).
Proof.
  intro l. induction l as [| y l' IH]; intros x H.
  - simpl. apply Sorted_cons. apply Sorted_nil. apply HdRel_nil.
  - rewrite bubble_equation. simpl. destruct (x <=? y) eqn:E.
    + apply le_all_cons_sorted.
      * apply Nat.leb_le in E.
        apply le_all_bubble.
        intros z Hz. simpl in Hz. destruct Hz as [Heq | Hin].
        -- subst. exact E.
        -- apply (Sorted_extends Nat.le_trans) in H. rewrite Forall_forall in H.
           apply H in Hin. lia.
      * apply IH. apply Sorted_inv in H. destruct H as [Hl' _]. exact Hl'.
    + apply le_all_cons_sorted.
      * apply Nat.leb_gt in E.
        apply le_all_bubble.
        intros z Hz. simpl in Hz. destruct Hz as [Heq | Hin].
        -- subst. lia.
        -- apply (Sorted_extends Nat.le_trans) in H. rewrite Forall_forall in H.
           apply H in Hin. exact Hin.
      * apply IH. apply Sorted_inv in H. destruct H as [Hl' _]. exact Hl'.
Qed.

(* bs sempre produz lista ordenada. *)
Lemma bs_sorted: forall l, Sorted le (bs l).
Proof.
  induction l as [| a l' IH]; simpl.
  - apply Sorted_nil.
  - apply bubble_cons_sorted. exact IH.
Qed.

(** O lema [bs_correto] a seguir, nos mostra que o algoritmo [bs] gera uma permutação da lista de entrada: *)

Lemma bs_permuta: forall l, Permutation l (bs l).
Proof.
  intro l. induction l.
  - simpl. apply perm_nil.
  - simpl. apply perm_trans with (l' := (a :: bs l)).
    + apply perm_skip. apply IHl.
    + apply bubble_perm.
Qed.

(** Por fim, a correção do algoritmo [bs] é obtida pelo teorema a seguir que estabelece que o algoritmo [bs] retorna uma permutação da lista de entrada que está ordenada: *)
    
(* CORREÇÃO: bs devolve uma permutação ordenada da entrada. *)
Theorem bs_correto: forall l, Sorted le (bs l) /\ Permutation l (bs l).
Proof.
  intro l. split.
  - apply bs_sorted.
  - apply bs_permuta.
Qed.

Print Assumptions bs_correto.

(** Repositório: %\url{https://github.com/flaviodemoura/bubble_sort}% *)
