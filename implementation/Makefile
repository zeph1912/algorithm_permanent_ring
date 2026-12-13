PYTHON ?= python3

.PHONY: check charges binary matrices profiles cycles symbolic
check: charges binary matrices profiles cycles symbolic
charges:
	@$(PYTHON) charges.py > .$@.tmp && diff -u results/$@.txt .$@.tmp
	@rm -f .$@.tmp
	@echo "$@ passed"
binary matrices profiles cycles:
	@$(PYTHON) checks.py $@ > .$@.tmp && diff -u results/$@.txt .$@.tmp
	@rm -f .$@.tmp
	@echo "$@ passed"
symbolic:
	@$(PYTHON) symbolic.py > .$@.tmp && diff -u results/$@.txt .$@.tmp
	@rm -f .$@.tmp
	@echo "$@ passed"
