# PGS 비종료 반례 인증서

파서 테이블 `P`의 비종료 반례는 **유한 입력 하나와 그 입력에서 끝없이 이어지는 실행**을 보증한다. 저장하는 데이터는 반복이 시작되는 head와 두 유한 경로다. `PGS.Negative.check P cert`가 `true`이면 `PGS.Negative.input P cert`가 바로 그 입력이다. 정리는 파서의 실제 초기 상태와 한 단계 실행 함수에 대해 성립한다. `PGS.negative_certificate_iff`는 이러한 인증서가 존재하는 것과 어떤 유한 입력에서 파서가 무한히 실행되는 것이 동치임을 보인다.

```coq
PGS.Negative.check P cert = true ->
SN.forever (SN.step_relation (PGS.run_step P))
  (PGS.run_initial P (PGS.Negative.input P cert))
```

## 진입점과 판정 범위

| 진입점 | 결과 |
| --- | --- |
| `PGS.classify_termination P` | 모든 유한 입력에서 종료한다는 증명, 또는 `parser_head_check P = Some h`인 head `h` |
| `PGS.diagnose_termination P` | 같은 종료 증명, 또는 검증을 통과한 `Negative.certificate`와 그 검증식의 증명 |
| `PGS.build_prepared_diagnostic G` | `inl e`는 테이블 생성 오류, `inr (inl cert)`는 생성된 테이블의 비종료 반례, `inr (inr prepared)`는 준비된 파서 |

먼저 `Compact.generate_checked`가 성공하면 종료 증명을 사용한다. 실패하면 정확한 판정기로 넘어간다. 그 안에서 `Exact.Frozen.check`는 고정 lookahead 단계 전체에 순환이 있는지 검사하므로, 시작 상태에서 갈 수 없는 순환도 찾는다. 이때 `Exact.Fallback.check`가 초기 head `(PdsChoose, P.(start_state))`에서 도달 가능한 고정 head의 순환을 검사한다. `Negative.of_head`가 사용하는 것은 최종 판정기의 head다. `Negative.of_head_preserves_head`는 생성한 인증서가 바로 그 값을 담는다는 정리다. `Exact.Check.compiled_check_some`은 그 head가 고정 단계에 속하고 초기 head에서 도달 가능하며, 자신으로 돌아오는 양의 길이 경로가 있음을 보증한다.

기존 `PGS.prepare`와 `PGS.build_prepared`는 상세 경로를 생성하지 않는다. `PGS.build_prepared_diagnostic_erases`는 상세 결과에서 반례를 `UncertifiedTermination`으로 바꾸면 기존 `build_prepared`의 결과와 같다는 정리다. `PGS.build_prepared_diagnostic_counterexample`는 문법에서 보고한 반례를 실제로 생성된 테이블과 그 입력의 무한 실행에 연결한다. [PGS 구현](../../theories/System/PGS.v)

## 경로 재생과 입력 복원

인증서의 head `(c,q)`는 pushdown 제어 상태 `c`와 스택 맨 위의 파서 상태 `q`로 이루어진다. `stem`과 `loop`는 원본 규칙 목록 `PGS.parser_pushdown P`에 대한 0부터 시작하는 인덱스 열이다. 검증기는 각 인덱스의 규칙을 찾아 현재 제어 상태와 스택 꼭대기가 규칙의 출발점과 일치하는지 확인한 뒤 pop, replace 또는 push를 수행한다. 규칙 번호는 해당 테이블과 규칙 열거 순서에 종속되므로, 보관한 인증서는 사용하려는 테이블에서 다시 검사한다.

| 경로 | 재생을 시작하는 구성 | 검증에 필요한 도착 구성 |
| --- | --- | --- |
| `stem` | `(PdsChoose, [P.(start_state)])` | 어떤 스택 꼬리 `s`에 대해 `(c, q :: s)` |
| 비어 있지 않은 `loop` | `(c, [q])` | 어떤 스택 열 `d`에 대해 `(c, q :: d)` |

반복 경로를 꼭대기 하나만 놓고 재생하는 이유는 같은 규칙들을 임의의 꼬리 위에서 다시 실행할 수 있음을 확인하기 위해서다. `Pushdown.positive_steps_append`와 `Pushdown.pump_forever`에 의해 `q :: s`에서 한 번 돌면 `q :: (d ++ s)`, 다시 돌면 `q :: (d ++ d ++ s)`에 이른다. `d`가 비어 있으면 같은 스택을 반복하고, 비어 있지 않으면 스택이 자란다. 반복마다 적어도 한 단계가 실행된다. [PushdownCertificate 구현](../../theories/Data/Automata.v)

입력 복원은 `stem`에서 실제 shift가 소비한 단말들을 순서대로 모으고 고정 lookahead를 덧붙인다. 고정한 기호가 EOF이면 덧붙이는 단말이 없고, 단말 `t`이면 `[t]`를 덧붙인다. 반복 구간에서는 입력을 소비하지 않는다. 고정 단계의 제어는 축약을 시작하는 `PdsReady`이거나 축약의 pop을 진행하는 `PdsPop`일 수 있다. `Negative.stem_diverges`와 `Negative.check_sound`가 이 계산을 위 무한 실행 정리에 연결한다.

## 인증서 생성 비용

`PushdownCertificate.generate`는 판정기가 정한 하나의 head에 대해 너비 우선 탐색을 두 번 한다. 첫 탐색은 초기 구성에서 해당 head까지의 경로를 찾는다. 둘째 탐색은 같은 head의 단일 원소 스택에서 출발해 한 단계 이상 거쳐 그 head에 복귀하는 경로를 찾는다. 각 탐색은 재생 가능한 경로의 존재로 종료를 증명하며 연료를 입력받지 않는다. 검증은 두 경로를 한 번씩 따라가므로 탐색을 다시 실행할 필요가 없다.

생성기는 각 구성에서 규칙 목록을 순회하고 실행 가능한 후속 구성과 역순 규칙 경로를 저장한다. 경로를 중복 제거하지 않으므로 분기 수와 탐색 깊이에 따라 한 층의 경로 수가 지수적으로 커질 수 있다. 반례 입력의 단말 수에 대한 최단성은 보장하지 않는다. 검증기도 규칙을 리스트 인덱스로 조회하므로 경로 길이 외에 규칙 목록의 길이가 조회 비용에 영향을 준다.

## 재현

다음 사례는 작은 테이블과 실제 문법에서 생성한 테이블의 실행 결과와 인증서 변조를 검사한다. [PGSNonterminationExamples.v](../../theories/Applications/PGSNonterminationExamples.v)

| 예제 | 결과 |
| --- | --- |
| `diagnose_initial_pump` | 초기 상태에서 EOF를 고정한 뒤 빈 규칙 축약이 스택을 계속 쌓는다. 반례 입력은 `[]`이다. |
| `diagnose_shifted_pump` | `0`을 shift하고 `1`을 lookahead로 고정한 뒤 같은 축약을 반복한다. 복원한 입력은 `[0; 1]`이다. |
| `unit_reduction_witness` | 입력 `[0]`에서 단위 규칙 축약 중 `PdsPop` head를 기준으로 반복한다. 같은 실행에서도 `PdsReady`에서 스택 꼬리에 의존하는 경로를 제시하면 `suffix_dependent_loop_rejected`에서 거부된다. |
| `diagnose_unreachable_pump`, `diagnose_shifts` | 각각 도달 불가능한 순환과 입력을 계속 소비하는 shift가 있는 테이블이다. 둘 다 모든 유한 입력에서 종료한다. |
| `diagnose_unit_grammar`, `unit_grammar_diverges` | 문법 `S → A b`, `A → A ∣ a`에서 `A → A`의 축약이 `b`의 shift보다 우선한다. 실제 생성기가 입력 `ab`를 복원하며 이 입력의 무한 실행이 증명된다. 기존 API의 결과는 `UncertifiedTermination`이다. |

저장소 루트에서 관련 파일을 컴파일하고, 대표 정리의 공리 의존성과 복원한 입력을 확인할 수 있다.

```sh
rocq makefile -f _CoqProject -o CoqMakefile
make -f CoqMakefile -j2 theories/Applications/PGSNonterminationExamples.vo
rocq repl -quiet -Q theories PnV <<'ROCQ'
Require Import PnV.Data.Automata.
Require Import PnV.System.PGS.
Require Import PnV.Applications.PGSNonterminationExamples.
Print Assumptions PushdownCertificate.generate.
Print Assumptions PGS.Negative.check_sound.
Print Assumptions PGS.build_prepared_diagnostic_counterexample.
Print Assumptions PGS.build_prepared_diagnostic_erases.
Eval vm_compute in PGSNonterminationExamples.checked_diagnosis PGSNonterminationExamples.shifted_loop.
ROCQ
```

2026-12-04에 Rocq 9.2로 인증서 모듈과 예제, 기존 우선순위 예제 및 `VerifiedFrontend`를 컴파일했다. `Print Assumptions`로 확인한 일반 pushdown 선언 32개, PGS 선언 35개, 예제 선언 26개가 모두 `Closed under the global context`였다. [GS.pdf의 종료성 정리](../../publicpdfs/GS.pdf)에도 검사 조건과 실제 입력에 대한 보증을 기술했다.
