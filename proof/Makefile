.PHONY: setup verify
setup:
	cd lean && lake exe cache get
verify:
	python3 check.py

.PHONY: replay
replay:
	cd lean && LEAN_NUM_THREADS=2 lake env leanchecker -v Permanent Monomial Audit Binary Charges CompletionDP FibreProof ReachBound Slices Strategies TerminalBridge
