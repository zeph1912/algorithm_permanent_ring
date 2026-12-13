PYTHON ?= python3
export PYTHONDONTWRITEBYTECODE=1
.PHONY: check tables implementation grid setup verify replay full integrity

check: integrity tables implementation

integrity:
	$(PYTHON) integrity.py
	$(PYTHON) proof/base/anc/verify_checksums.py

tables:
	@$(PYTHON) search/tables.py > .tables.tmp && diff -u search/tables.txt .tables.tmp
	@rm -f .tables.tmp
	@echo "Both certificates regenerated"

implementation:
	$(MAKE) -C implementation check

grid:
	$(PYTHON) search/mix.py > .grid.tmp
	$(PYTHON) search/tables.py --grid .grid.tmp > .tables-grid.tmp
	diff -u search/tables.txt .tables-grid.tmp
	@echo "Grid produced both published tables. Proposal log is in .grid.tmp"

setup verify replay:
	$(MAKE) -C proof $@

full:
	$(MAKE) check
	$(MAKE) setup
	$(MAKE) verify
	$(MAKE) replay
